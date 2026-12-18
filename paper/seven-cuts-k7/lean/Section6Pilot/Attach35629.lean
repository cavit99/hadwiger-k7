import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic35629
namespace Section6Pilot.Attach35629
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask35629 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[37, 74, 16], [37, 10, 80], [37, 10, 16, 64], [5, 74, 48], [5, 10, 112], [5, 10, 48, 64], [5, 74, 16, 32], [5, 10, 80, 32], [5, 10, 16, 96], [5, 10, 16, 32, 64], [37, 82, 8], [37, 18, 72], [37, 18, 8, 64], [5, 82, 40], [5, 18, 104], [5, 18, 40, 64], [5, 82, 8, 32], [5, 18, 72, 32], [5, 18, 8, 96], [5, 18, 8, 32, 64], [37, 66, 8, 16], [37, 2, 72, 16], [37, 2, 8, 80], [37, 2, 8, 16, 64], [5, 66, 40, 16], [5, 2, 104, 16], [5, 2, 40, 80], [5, 2, 40, 16, 64], [5, 66, 8, 48], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 66, 8, 16, 32], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [49, 74, 4], [49, 10, 68], [49, 10, 4, 64], [17, 74, 36], [17, 10, 100], [17, 10, 36, 64], [17, 74, 4, 32], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [33, 74, 4, 16], [33, 10, 68, 16], [33, 10, 4, 80], [33, 10, 4, 16, 64], [1, 74, 36, 16], [1, 10, 100, 16], [1, 10, 36, 80], [1, 10, 36, 16, 64], [1, 74, 4, 48], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 74, 4, 16, 32], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [49, 66, 4, 8], [49, 2, 68, 8], [49, 2, 4, 72], [49, 2, 4, 8, 64], [17, 66, 36, 8], [17, 2, 100, 8], [17, 2, 36, 72], [17, 2, 36, 8, 64], [17, 66, 4, 40], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 66, 4, 8, 32], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [33, 82, 4, 8], [33, 18, 68, 8], [33, 18, 4, 72], [33, 18, 4, 8, 64], [1, 82, 36, 8], [1, 18, 100, 8], [1, 18, 36, 72], [1, 18, 36, 8, 64], [1, 82, 4, 40], [1, 18, 68, 40], [1, 18, 4, 104], [1, 18, 4, 40, 64], [1, 82, 4, 8, 32], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 36, 8, 16], [1, 2, 100, 8, 16], [1, 2, 36, 72, 16], [1, 2, 36, 8, 80], [1, 2, 36, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 247 => some ⟨false,112,15⟩
  | 248 => some ⟨true,112,15⟩
  | 249 => some ⟨false,112,13⟩
  | 250 => some ⟨true,112,13⟩
  | 251 => some ⟨false,112,11⟩
  | 252 => some ⟨true,112,11⟩
  | 253 => some ⟨false,112,9⟩
  | 254 => some ⟨true,112,9⟩
  | 255 => some ⟨false,112,7⟩
  | 256 => some ⟨true,112,7⟩
  | 257 => some ⟨false,112,5⟩
  | 258 => some ⟨true,112,5⟩
  | 259 => some ⟨false,112,3⟩
  | 260 => some ⟨true,112,3⟩
  | 261 => some ⟨false,112,1⟩
  | 262 => some ⟨true,112,1⟩
  | 263 => some ⟨false,104,23⟩
  | 264 => some ⟨true,104,23⟩
  | 265 => some ⟨false,104,21⟩
  | 266 => some ⟨true,104,21⟩
  | 267 => some ⟨false,104,19⟩
  | 268 => some ⟨true,104,19⟩
  | 269 => some ⟨false,104,17⟩
  | 270 => some ⟨true,104,17⟩
  | 271 => some ⟨false,104,7⟩
  | 272 => some ⟨true,104,7⟩
  | 273 => some ⟨false,104,5⟩
  | 274 => some ⟨true,104,5⟩
  | 275 => some ⟨false,104,3⟩
  | 276 => some ⟨true,104,3⟩
  | 277 => some ⟨false,104,1⟩
  | 278 => some ⟨true,104,1⟩
  | 279 => some ⟨false,100,27⟩
  | 280 => some ⟨true,100,27⟩
  | 281 => some ⟨false,100,25⟩
  | 282 => some ⟨true,100,25⟩
  | 283 => some ⟨false,100,19⟩
  | 284 => some ⟨true,100,19⟩
  | 285 => some ⟨false,100,17⟩
  | 286 => some ⟨true,100,17⟩
  | 287 => some ⟨false,100,11⟩
  | 288 => some ⟨true,100,11⟩
  | 289 => some ⟨false,100,9⟩
  | 290 => some ⟨true,100,9⟩
  | 291 => some ⟨false,100,3⟩
  | 292 => some ⟨true,100,3⟩
  | 293 => some ⟨false,100,1⟩
  | 294 => some ⟨true,100,1⟩
  | 295 => some ⟨false,88,39⟩
  | 296 => some ⟨true,88,39⟩
  | 297 => some ⟨false,88,37⟩
  | 298 => some ⟨true,88,37⟩
  | 299 => some ⟨false,88,35⟩
  | 300 => some ⟨true,88,35⟩
  | 301 => some ⟨false,88,33⟩
  | 302 => some ⟨true,88,33⟩
  | 303 => some ⟨false,88,7⟩
  | 304 => some ⟨true,88,7⟩
  | 305 => some ⟨false,88,5⟩
  | 306 => some ⟨true,88,5⟩
  | 307 => some ⟨false,88,3⟩
  | 308 => some ⟨true,88,3⟩
  | 309 => some ⟨false,88,1⟩
  | 310 => some ⟨true,88,1⟩
  | 311 => some ⟨false,84,43⟩
  | 312 => some ⟨true,84,43⟩
  | 313 => some ⟨false,84,41⟩
  | 314 => some ⟨true,84,41⟩
  | 315 => some ⟨false,84,35⟩
  | 316 => some ⟨true,84,35⟩
  | 317 => some ⟨false,84,33⟩
  | 318 => some ⟨true,84,33⟩
  | 319 => some ⟨false,84,11⟩
  | 320 => some ⟨true,84,11⟩
  | 321 => some ⟨false,84,9⟩
  | 322 => some ⟨true,84,9⟩
  | 323 => some ⟨false,84,3⟩
  | 324 => some ⟨true,84,3⟩
  | 325 => some ⟨false,84,1⟩
  | 326 => some ⟨true,84,1⟩
  | 327 => some ⟨false,82,45⟩
  | 328 => some ⟨true,82,45⟩
  | 329 => some ⟨false,82,41⟩
  | 330 => some ⟨true,82,41⟩
  | 331 => some ⟨false,82,37⟩
  | 332 => some ⟨true,82,37⟩
  | 333 => some ⟨false,82,33⟩
  | 334 => some ⟨true,82,33⟩
  | 335 => some ⟨false,82,13⟩
  | 336 => some ⟨true,82,13⟩
  | 337 => some ⟨false,82,9⟩
  | 338 => some ⟨true,82,9⟩
  | 339 => some ⟨false,82,5⟩
  | 340 => some ⟨true,82,5⟩
  | 341 => some ⟨false,82,1⟩
  | 342 => some ⟨true,82,1⟩
  | 343 => some ⟨false,81,46⟩
  | 344 => some ⟨true,81,46⟩
  | 345 => some ⟨false,81,42⟩
  | 346 => some ⟨true,81,42⟩
  | 347 => some ⟨false,81,38⟩
  | 348 => some ⟨true,81,38⟩
  | 349 => some ⟨false,81,34⟩
  | 350 => some ⟨true,81,34⟩
  | 351 => some ⟨false,81,14⟩
  | 352 => some ⟨true,81,14⟩
  | 353 => some ⟨false,81,10⟩
  | 354 => some ⟨true,81,10⟩
  | 355 => some ⟨false,81,6⟩
  | 356 => some ⟨true,81,6⟩
  | 357 => some ⟨false,81,2⟩
  | 358 => some ⟨true,81,2⟩
  | 359 => some ⟨false,76,51⟩
  | 360 => some ⟨true,76,51⟩
  | 361 => some ⟨false,76,49⟩
  | 362 => some ⟨true,76,49⟩
  | 363 => some ⟨false,76,35⟩
  | 364 => some ⟨true,76,35⟩
  | 365 => some ⟨false,76,33⟩
  | 366 => some ⟨true,76,33⟩
  | 367 => some ⟨false,76,19⟩
  | 368 => some ⟨true,76,19⟩
  | 369 => some ⟨false,76,17⟩
  | 370 => some ⟨true,76,17⟩
  | 371 => some ⟨false,76,3⟩
  | 372 => some ⟨true,76,3⟩
  | 373 => some ⟨false,76,1⟩
  | 374 => some ⟨true,76,1⟩
  | 375 => some ⟨false,74,53⟩
  | 376 => some ⟨true,74,53⟩
  | 377 => some ⟨false,74,49⟩
  | 378 => some ⟨true,74,49⟩
  | 379 => some ⟨false,74,37⟩
  | 380 => some ⟨true,74,37⟩
  | 381 => some ⟨false,74,33⟩
  | 382 => some ⟨true,74,33⟩
  | 383 => some ⟨false,74,21⟩
  | 384 => some ⟨true,74,21⟩
  | 385 => some ⟨false,74,17⟩
  | 386 => some ⟨true,74,17⟩
  | 387 => some ⟨false,74,5⟩
  | 388 => some ⟨true,74,5⟩
  | 389 => some ⟨false,74,1⟩
  | 390 => some ⟨true,74,1⟩
  | 391 => some ⟨false,73,54⟩
  | 392 => some ⟨true,73,54⟩
  | 393 => some ⟨false,73,50⟩
  | 394 => some ⟨true,73,50⟩
  | 395 => some ⟨false,73,38⟩
  | 396 => some ⟨true,73,38⟩
  | 397 => some ⟨false,73,34⟩
  | 398 => some ⟨true,73,34⟩
  | 399 => some ⟨false,73,22⟩
  | 400 => some ⟨true,73,22⟩
  | 401 => some ⟨false,73,18⟩
  | 402 => some ⟨true,73,18⟩
  | 403 => some ⟨false,73,6⟩
  | 404 => some ⟨true,73,6⟩
  | 405 => some ⟨false,73,2⟩
  | 406 => some ⟨true,73,2⟩
  | 407 => some ⟨false,70,57⟩
  | 408 => some ⟨true,70,57⟩
  | 409 => some ⟨false,70,49⟩
  | 410 => some ⟨true,70,49⟩
  | 411 => some ⟨false,70,41⟩
  | 412 => some ⟨true,70,41⟩
  | 413 => some ⟨false,70,33⟩
  | 414 => some ⟨true,70,33⟩
  | 415 => some ⟨false,70,25⟩
  | 416 => some ⟨true,70,25⟩
  | 417 => some ⟨false,70,17⟩
  | 418 => some ⟨true,70,17⟩
  | 419 => some ⟨false,70,9⟩
  | 420 => some ⟨true,70,9⟩
  | 421 => some ⟨false,70,1⟩
  | 422 => some ⟨true,70,1⟩
  | 423 => some ⟨false,69,58⟩
  | 424 => some ⟨true,69,58⟩
  | 425 => some ⟨false,69,50⟩
  | 426 => some ⟨true,69,50⟩
  | 427 => some ⟨false,69,42⟩
  | 428 => some ⟨true,69,42⟩
  | 429 => some ⟨false,69,34⟩
  | 430 => some ⟨true,69,34⟩
  | 431 => some ⟨false,69,26⟩
  | 432 => some ⟨true,69,26⟩
  | 433 => some ⟨false,69,18⟩
  | 434 => some ⟨true,69,18⟩
  | 435 => some ⟨false,69,10⟩
  | 436 => some ⟨true,69,10⟩
  | 437 => some ⟨false,69,2⟩
  | 438 => some ⟨true,69,2⟩
  | 439 => some ⟨false,56,71⟩
  | 440 => some ⟨true,56,71⟩
  | 441 => some ⟨false,56,69⟩
  | 442 => some ⟨true,56,69⟩
  | 443 => some ⟨false,56,67⟩
  | 444 => some ⟨true,56,67⟩
  | 445 => some ⟨false,56,65⟩
  | 446 => some ⟨true,56,65⟩
  | 447 => some ⟨false,56,7⟩
  | 448 => some ⟨true,56,7⟩
  | 449 => some ⟨false,56,5⟩
  | 450 => some ⟨true,56,5⟩
  | 451 => some ⟨false,56,3⟩
  | 452 => some ⟨true,56,3⟩
  | 453 => some ⟨false,56,1⟩
  | 454 => some ⟨true,56,1⟩
  | 455 => some ⟨false,52,75⟩
  | 456 => some ⟨true,52,75⟩
  | 457 => some ⟨false,52,73⟩
  | 458 => some ⟨true,52,73⟩
  | 459 => some ⟨false,52,67⟩
  | 460 => some ⟨true,52,67⟩
  | 461 => some ⟨false,52,65⟩
  | 462 => some ⟨true,52,65⟩
  | 463 => some ⟨false,52,11⟩
  | 464 => some ⟨true,52,11⟩
  | 465 => some ⟨false,52,9⟩
  | 466 => some ⟨true,52,9⟩
  | 467 => some ⟨false,52,3⟩
  | 468 => some ⟨true,52,3⟩
  | 469 => some ⟨false,52,1⟩
  | 470 => some ⟨true,52,1⟩
  | 471 => some ⟨false,50,77⟩
  | 472 => some ⟨true,50,77⟩
  | 473 => some ⟨false,50,73⟩
  | 474 => some ⟨true,50,73⟩
  | 475 => some ⟨false,50,69⟩
  | 476 => some ⟨true,50,69⟩
  | 477 => some ⟨false,50,65⟩
  | 478 => some ⟨true,50,65⟩
  | 479 => some ⟨false,50,13⟩
  | 480 => some ⟨true,50,13⟩
  | 481 => some ⟨false,50,9⟩
  | 482 => some ⟨true,50,9⟩
  | 483 => some ⟨false,50,5⟩
  | 484 => some ⟨true,50,5⟩
  | 485 => some ⟨false,50,1⟩
  | 486 => some ⟨true,50,1⟩
  | 487 => some ⟨false,49,78⟩
  | 488 => some ⟨true,49,78⟩
  | 489 => some ⟨false,49,74⟩
  | 490 => some ⟨true,49,74⟩
  | 491 => some ⟨false,49,70⟩
  | 492 => some ⟨true,49,70⟩
  | 493 => some ⟨false,49,66⟩
  | 494 => some ⟨true,49,66⟩
  | 495 => some ⟨false,49,14⟩
  | 496 => some ⟨true,49,14⟩
  | 497 => some ⟨false,49,10⟩
  | 498 => some ⟨true,49,10⟩
  | 499 => some ⟨false,49,6⟩
  | 500 => some ⟨true,49,6⟩
  | 501 => some ⟨false,49,2⟩
  | 502 => some ⟨true,49,2⟩
  | 503 => some ⟨false,44,83⟩
  | 504 => some ⟨true,44,83⟩
  | 505 => some ⟨false,44,81⟩
  | 506 => some ⟨true,44,81⟩
  | 507 => some ⟨false,44,67⟩
  | 508 => some ⟨true,44,67⟩
  | 509 => some ⟨false,44,65⟩
  | 510 => some ⟨true,44,65⟩
  | 511 => some ⟨false,44,19⟩
  | 512 => some ⟨true,44,19⟩
  | 513 => some ⟨false,44,17⟩
  | 514 => some ⟨true,44,17⟩
  | 515 => some ⟨false,44,3⟩
  | 516 => some ⟨true,44,3⟩
  | 517 => some ⟨false,44,1⟩
  | 518 => some ⟨true,44,1⟩
  | 519 => some ⟨false,42,85⟩
  | 520 => some ⟨true,42,85⟩
  | 521 => some ⟨false,42,81⟩
  | 522 => some ⟨true,42,81⟩
  | 523 => some ⟨false,42,69⟩
  | 524 => some ⟨true,42,69⟩
  | 525 => some ⟨false,42,65⟩
  | 526 => some ⟨true,42,65⟩
  | 527 => some ⟨false,42,21⟩
  | 528 => some ⟨true,42,21⟩
  | 529 => some ⟨false,42,17⟩
  | 530 => some ⟨true,42,17⟩
  | 531 => some ⟨false,42,5⟩
  | 532 => some ⟨true,42,5⟩
  | 533 => some ⟨false,42,1⟩
  | 534 => some ⟨true,42,1⟩
  | 535 => some ⟨false,41,86⟩
  | 536 => some ⟨true,41,86⟩
  | 537 => some ⟨false,41,82⟩
  | 538 => some ⟨true,41,82⟩
  | 539 => some ⟨false,41,70⟩
  | 540 => some ⟨true,41,70⟩
  | 541 => some ⟨false,41,66⟩
  | 542 => some ⟨true,41,66⟩
  | 543 => some ⟨false,41,22⟩
  | 544 => some ⟨true,41,22⟩
  | 545 => some ⟨false,41,18⟩
  | 546 => some ⟨true,41,18⟩
  | 547 => some ⟨false,41,6⟩
  | 548 => some ⟨true,41,6⟩
  | 549 => some ⟨false,41,2⟩
  | 550 => some ⟨true,41,2⟩
  | 551 => some ⟨false,38,89⟩
  | 552 => some ⟨true,38,89⟩
  | 553 => some ⟨false,38,81⟩
  | 554 => some ⟨true,38,81⟩
  | 555 => some ⟨false,38,73⟩
  | 556 => some ⟨true,38,73⟩
  | 557 => some ⟨false,38,65⟩
  | 558 => some ⟨true,38,65⟩
  | 559 => some ⟨false,38,25⟩
  | 560 => some ⟨true,38,25⟩
  | 561 => some ⟨false,38,17⟩
  | 562 => some ⟨true,38,17⟩
  | 563 => some ⟨false,38,9⟩
  | 564 => some ⟨true,38,9⟩
  | 565 => some ⟨false,38,1⟩
  | 566 => some ⟨true,38,1⟩
  | 567 => some ⟨false,37,90⟩
  | 568 => some ⟨true,37,90⟩
  | 569 => some ⟨false,37,82⟩
  | 570 => some ⟨true,37,82⟩
  | 571 => some ⟨false,37,74⟩
  | 572 => some ⟨true,37,74⟩
  | 573 => some ⟨false,37,66⟩
  | 574 => some ⟨true,37,66⟩
  | 575 => some ⟨false,37,26⟩
  | 576 => some ⟨true,37,26⟩
  | 577 => some ⟨false,37,18⟩
  | 578 => some ⟨true,37,18⟩
  | 579 => some ⟨false,37,10⟩
  | 580 => some ⟨true,37,10⟩
  | 581 => some ⟨false,37,2⟩
  | 582 => some ⟨true,37,2⟩
  | 583 => some ⟨false,28,99⟩
  | 584 => some ⟨true,28,99⟩
  | 585 => some ⟨false,28,97⟩
  | 586 => some ⟨true,28,97⟩
  | 587 => some ⟨false,28,67⟩
  | 588 => some ⟨true,28,67⟩
  | 589 => some ⟨false,28,65⟩
  | 590 => some ⟨true,28,65⟩
  | 591 => some ⟨false,28,35⟩
  | 592 => some ⟨true,28,35⟩
  | 593 => some ⟨false,28,33⟩
  | 594 => some ⟨true,28,33⟩
  | 595 => some ⟨false,28,3⟩
  | 596 => some ⟨true,28,3⟩
  | 597 => some ⟨false,28,1⟩
  | 598 => some ⟨true,28,1⟩
  | 599 => some ⟨false,26,101⟩
  | 600 => some ⟨true,26,101⟩
  | 601 => some ⟨false,26,97⟩
  | 602 => some ⟨true,26,97⟩
  | 603 => some ⟨false,26,69⟩
  | 604 => some ⟨true,26,69⟩
  | 605 => some ⟨false,26,65⟩
  | 606 => some ⟨true,26,65⟩
  | 607 => some ⟨false,26,37⟩
  | 608 => some ⟨true,26,37⟩
  | 609 => some ⟨false,26,33⟩
  | 610 => some ⟨true,26,33⟩
  | 611 => some ⟨false,26,5⟩
  | 612 => some ⟨true,26,5⟩
  | 613 => some ⟨false,26,1⟩
  | 614 => some ⟨true,26,1⟩
  | 615 => some ⟨false,25,102⟩
  | 616 => some ⟨true,25,102⟩
  | 617 => some ⟨false,25,98⟩
  | 618 => some ⟨true,25,98⟩
  | 619 => some ⟨false,25,70⟩
  | 620 => some ⟨true,25,70⟩
  | 621 => some ⟨false,25,66⟩
  | 622 => some ⟨true,25,66⟩
  | 623 => some ⟨false,25,38⟩
  | 624 => some ⟨true,25,38⟩
  | 625 => some ⟨false,25,34⟩
  | 626 => some ⟨true,25,34⟩
  | 627 => some ⟨false,25,6⟩
  | 628 => some ⟨true,25,6⟩
  | 629 => some ⟨false,25,2⟩
  | 630 => some ⟨true,25,2⟩
  | 631 => some ⟨false,22,105⟩
  | 632 => some ⟨true,22,105⟩
  | 633 => some ⟨false,22,97⟩
  | 634 => some ⟨true,22,97⟩
  | 635 => some ⟨false,22,73⟩
  | 636 => some ⟨true,22,73⟩
  | 637 => some ⟨false,22,65⟩
  | 638 => some ⟨true,22,65⟩
  | 639 => some ⟨false,22,41⟩
  | 640 => some ⟨true,22,41⟩
  | 641 => some ⟨false,22,33⟩
  | 642 => some ⟨true,22,33⟩
  | 643 => some ⟨false,22,9⟩
  | 644 => some ⟨true,22,9⟩
  | 645 => some ⟨false,22,1⟩
  | 646 => some ⟨true,22,1⟩
  | 647 => some ⟨false,21,106⟩
  | 648 => some ⟨true,21,106⟩
  | 649 => some ⟨false,21,98⟩
  | 650 => some ⟨true,21,98⟩
  | 651 => some ⟨false,21,74⟩
  | 652 => some ⟨true,21,74⟩
  | 653 => some ⟨false,21,66⟩
  | 654 => some ⟨true,21,66⟩
  | 655 => some ⟨false,21,42⟩
  | 656 => some ⟨true,21,42⟩
  | 657 => some ⟨false,21,34⟩
  | 658 => some ⟨true,21,34⟩
  | 659 => some ⟨false,21,10⟩
  | 660 => some ⟨true,21,10⟩
  | 661 => some ⟨false,21,2⟩
  | 662 => some ⟨true,21,2⟩
  | 663 => some ⟨false,19,108⟩
  | 664 => some ⟨true,19,108⟩
  | 665 => some ⟨false,19,100⟩
  | 666 => some ⟨true,19,100⟩
  | 667 => some ⟨false,19,76⟩
  | 668 => some ⟨true,19,76⟩
  | 669 => some ⟨false,19,68⟩
  | 670 => some ⟨true,19,68⟩
  | 671 => some ⟨false,19,44⟩
  | 672 => some ⟨true,19,44⟩
  | 673 => some ⟨false,19,36⟩
  | 674 => some ⟨true,19,36⟩
  | 675 => some ⟨false,19,12⟩
  | 676 => some ⟨true,19,12⟩
  | 677 => some ⟨false,19,4⟩
  | 678 => some ⟨true,19,4⟩
  | 679 => some ⟨false,14,113⟩
  | 680 => some ⟨true,14,113⟩
  | 681 => some ⟨false,14,97⟩
  | 682 => some ⟨true,14,97⟩
  | 683 => some ⟨false,14,81⟩
  | 684 => some ⟨true,14,81⟩
  | 685 => some ⟨false,14,65⟩
  | 686 => some ⟨true,14,65⟩
  | 687 => some ⟨false,14,49⟩
  | 688 => some ⟨true,14,49⟩
  | 689 => some ⟨false,14,33⟩
  | 690 => some ⟨true,14,33⟩
  | 691 => some ⟨false,14,17⟩
  | 692 => some ⟨true,14,17⟩
  | 693 => some ⟨false,14,1⟩
  | 694 => some ⟨true,14,1⟩
  | 695 => some ⟨false,13,114⟩
  | 696 => some ⟨true,13,114⟩
  | 697 => some ⟨false,13,98⟩
  | 698 => some ⟨true,13,98⟩
  | 699 => some ⟨false,13,82⟩
  | 700 => some ⟨true,13,82⟩
  | 701 => some ⟨false,13,66⟩
  | 702 => some ⟨true,13,66⟩
  | 703 => some ⟨false,13,50⟩
  | 704 => some ⟨true,13,50⟩
  | 705 => some ⟨false,13,34⟩
  | 706 => some ⟨true,13,34⟩
  | 707 => some ⟨false,13,18⟩
  | 708 => some ⟨true,13,18⟩
  | 709 => some ⟨false,13,2⟩
  | 710 => some ⟨true,13,2⟩
  | 711 => some ⟨false,11,116⟩
  | 712 => some ⟨true,11,116⟩
  | 713 => some ⟨false,11,100⟩
  | 714 => some ⟨true,11,100⟩
  | 715 => some ⟨false,11,84⟩
  | 716 => some ⟨true,11,84⟩
  | 717 => some ⟨false,11,68⟩
  | 718 => some ⟨true,11,68⟩
  | 719 => some ⟨false,11,52⟩
  | 720 => some ⟨true,11,52⟩
  | 721 => some ⟨false,11,36⟩
  | 722 => some ⟨true,11,36⟩
  | 723 => some ⟨false,11,20⟩
  | 724 => some ⟨true,11,20⟩
  | 725 => some ⟨false,11,4⟩
  | 726 => some ⟨true,11,4⟩
  | 727 => some ⟨false,7,120⟩
  | 728 => some ⟨true,7,120⟩
  | 729 => some ⟨false,7,104⟩
  | 730 => some ⟨true,7,104⟩
  | 731 => some ⟨false,7,88⟩
  | 732 => some ⟨true,7,88⟩
  | 733 => some ⟨false,7,72⟩
  | 734 => some ⟨true,7,72⟩
  | 735 => some ⟨false,7,56⟩
  | 736 => some ⟨true,7,56⟩
  | 737 => some ⟨false,7,40⟩
  | 738 => some ⟨true,7,40⟩
  | 739 => some ⟨false,7,24⟩
  | 740 => some ⟨true,7,24⟩
  | 741 => some ⟨false,7,8⟩
  | 742 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 123, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row587 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 112 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row588 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row589 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 112 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row590 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row677 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 114 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row678 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row679 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 114 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row680 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row681 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 114 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row682 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row689 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [124, 144] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 114 37 66 = [124, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row692 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 37 80 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row801 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 116 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row802 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row811 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 116 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row812 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row821 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 116 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row824 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row927 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 118 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row928 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row933 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 118 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row934 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1035 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 120 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1036 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1041 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 120 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1042 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1055 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 120 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1057 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 120 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1058 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1161 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1162 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1164 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1167 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1170 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1172 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1175 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1176 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1177 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1179 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1180 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1196 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 37 80 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1205 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 122 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1210 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1377 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 124 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1378 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1379 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 124 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1384 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1389 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 124 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1390 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1493 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 113 126 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1494 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1496 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1499 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 113 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1500 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1506 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 33 74 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1508 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1521 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 113 126 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1617 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [247, 249, 251, 253, 255, 257, 259, 261] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 35629 i j = true →
      (10 : Nat).testBit i.val ≠ (10 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (10 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1618 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [248, 250, 252, 254, 256, 258, 260, 262] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 35629 i j = true →
      (10 : Nat).testBit i.val ≠ (10 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (10 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1619 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 104 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1620 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1623 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 104 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1624 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1635 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 104 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1723 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 106 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1724 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1725 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 106 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1733 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 106 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1734 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1739 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 106 37 66 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1754 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1881 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 108 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1882 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1890 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1895 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 108 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1913 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 108 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2021 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 110 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2028 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2034 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 33 74 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2035 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [127, 179] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 110 48 74 = [127, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2036 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2160 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2161 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 120 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2165 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 120 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2166 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2177 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [153, 190, 239] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 120 72 48 = [153, 190, 239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2259 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 122 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2260 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2261 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 122 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2262 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2267 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 122 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2268 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2447 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 124 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2448 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2449 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 124 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2450 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2541 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 105 126 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2542 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2549 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 105 126 33 74 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2550 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 74 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2576 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [12, 22, 67, 84, 101] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 72 = [12, 22, 67, 84, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2647 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [263, 265, 267, 269, 271, 273, 275, 277] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 35629 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row2648 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [264, 266, 268, 270, 272, 274, 276, 278] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 35629 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row2649 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 100 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2665 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 100 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2753 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 102 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2859 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 108 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2861 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 108 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3001 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 110 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3025 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 110 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3193 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 116 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3293 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 118 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3295 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 118 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3425 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 124 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3527 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 101 126 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3549 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 101 126 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3677 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [279, 281, 283, 285, 287, 289, 291, 293] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 35629 i j = true →
      (17 : Nat).testBit i.val ≠ (17 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (17 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 285) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 287) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 289) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 291) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 293) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)

theorem row3679 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 88 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3680 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3682 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3702 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [41, 44, 71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 17 72 = [41, 44, 71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3776 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3778 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3781 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 90 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3782 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3784 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3792 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3812 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 17 74 = [41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3954 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [39, 66] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 49 68 = [39, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3955 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 92 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3956 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3976 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [41, 44, 71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 17 72 = [41, 44, 71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3982 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [1, 12, 22, 48, 84, 101] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 33 72 = [1, 12, 22, 48, 84, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4049 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 94 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4050 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4054 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4058 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 17 74 = [41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4060 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 33 74 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4108 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [12, 22, 84, 101] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 33 72 = [12, 22, 84, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4167 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 120 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4168 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4287 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 93 122 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4288 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4447 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 124 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4448 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4577 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 89 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4578 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4677 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [295, 297, 299, 301, 303, 305, 307, 309] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 35629 i j = true →
      (37 : Nat).testBit i.val ≠ (37 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (37 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 295) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 297) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 299) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)

theorem row4678 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [296, 298, 300, 302, 304, 306, 308, 310] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 35629 i j = true →
      (37 : Nat).testBit i.val ≠ (37 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (37 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 1 from ⟨z,hi⟩)

theorem row4683 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 84 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4684 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4769 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 86 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4774 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4775 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 86 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4783 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [125, 146] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 86 37 80 = [125, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4883 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 92 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4889 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 92 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4890 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4971 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 94 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4973 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 94 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4974 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4988 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4989 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 94 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4994 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 37 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5003 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [125, 146] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 94 37 80 = [125, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5014 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5151 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 116 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5161 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 116 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5162 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5283 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 93 118 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5284 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5392 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5393 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 124 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5403 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 124 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5404 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5530 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5545 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 85 126 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5546 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5685 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [311, 313, 315, 317, 319, 321, 323, 325] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 35629 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)

theorem row5686 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [312, 314, 316, 318, 320, 322, 324, 326] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 35629 i j = true →
      (33 : Nat).testBit i.val ≠ (33 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (33 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)

theorem row5687 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 82 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5688 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5689 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 82 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5690 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5691 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 82 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5692 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5694 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5700 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [1, 21] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 37 66 = [1, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5704 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5789 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 86 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5790 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5793 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 86 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5794 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5889 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5890 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5891 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5892 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5895 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5896 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5897 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 33 74 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5898 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5900 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5901 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5902 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5903 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5904 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5905 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5906 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5908 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5923 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 49 10 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5927 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 90 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6057 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 94 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6058 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6060 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6061 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 94 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6062 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6063 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 94 49 10 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6064 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6068 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 33 74 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6077 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 94 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6078 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6179 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 114 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6180 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6291 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 118 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6292 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6299 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 118 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6300 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6307 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 118 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6405 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 122 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6406 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6425 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 122 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6426 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6575 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 83 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6576 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6577 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 83 126 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6578 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6583 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 83 126 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6584 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6683 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [327, 329, 331, 333, 335, 337, 339, 341] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 35629 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 1 from ⟨z,hi⟩)

theorem row6684 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [328, 330, 332, 334, 336, 338, 340, 342] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 35629 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 334) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 336) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 342) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 1 from ⟨z,hi⟩)

theorem row6685 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 81 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6686 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6691 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 81 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6692 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6694 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6779 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 85 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6780 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6796 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6800 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6934 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6937 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 89 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6938 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6939 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 89 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6940 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6963 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [164, 167, 194, 198, 202] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 89 17 72 = [164, 167, 194, 198, 202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6964 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [41, 44, 71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 17 72 = [41, 44, 71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7038 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7043 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 93 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7044 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7064 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [41, 44, 71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 17 72 = [41, 44, 71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7145 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 113 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7146 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7148 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7149 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 113 72 49 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7153 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 113 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7154 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7158 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 74 33 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7186 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 72 17 = [71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7273 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7274 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7275 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7276 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7279 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7281 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 74 33 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7282 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 74 33 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7284 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7285 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 72 49 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7290 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 82 36 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7307 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 117 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7362 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 72 17 = [71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7457 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 121 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7458 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 121 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7464 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 121 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7585 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 83 125 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7586 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 125 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7587 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 83 125 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7588 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 125 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7705 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [343, 345, 347, 349, 351, 353, 355, 357] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 2 from ⟨z,hi⟩)

theorem row7706 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [344, 346, 348, 350, 352, 354, 356, 358] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 344) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 346) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 348) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 2 from ⟨z,hi⟩)

theorem row7713 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 76 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7714 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7804 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7805 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 78 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7815 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 78 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7937 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 92 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7938 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8015 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 94 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8018 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8029 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 94 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8162 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8173 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 108 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8298 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8307 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 93 110 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8445 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 124 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8446 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8447 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 124 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8545 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 77 126 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8546 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8547 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 77 126 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8657 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [359, 361, 363, 365, 367, 369, 371, 373] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row8658 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [360, 362, 364, 366, 368, 370, 372, 374] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row8660 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8661 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 74 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8662 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8666 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8667 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 74 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8673 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 74 37 66 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8775 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 78 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8776 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8778 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8779 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 78 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8780 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8887 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 90 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8888 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8894 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8899 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 90 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9031 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 94 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9032 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9039 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 94 33 74 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9040 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 33 74 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9127 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 106 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9128 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9141 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 106 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9142 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9147 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [190, 194, 202] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 106 17 72 = [190, 194, 202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9263 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9264 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9273 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 110 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9274 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9291 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 110 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9399 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 122 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9400 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9401 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 122 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9527 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 75 126 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9528 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9595 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [375, 377, 379, 381, 383, 385, 387, 389] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row9596 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [376, 378, 380, 382, 384, 386, 388, 390] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row9597 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 73 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9598 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9599 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 73 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9600 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9609 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [164, 167, 194, 198, 202] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 73 17 72 = [164, 167, 194, 198, 202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9681 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 77 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9682 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9687 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 77 74 5 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9688 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9689 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 77 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9714 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [12, 18, 22, 30, 34] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 72 5 = [12, 18, 22, 30, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9719 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [164, 167, 194, 198, 202] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 77 17 72 = [164, 167, 194, 198, 202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9799 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 89 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9800 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9805 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 89 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9806 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9809 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 89 74 17 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9897 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 93 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9898 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9903 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 93 74 5 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9904 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9905 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 93 74 17 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10027 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 105 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10028 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10031 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 105 82 33 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10032 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 82 33 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10043 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 105 74 33 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10044 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 74 33 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10141 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 109 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10142 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10143 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 109 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10144 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10147 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 109 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10148 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10151 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 109 82 36 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10157 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 109 74 5 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10303 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 121 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10304 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10305 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [188] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 121 66 49 = [188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10306 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10307 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 121 72 49 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10313 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 121 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10318 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 74 33 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10354 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [12, 22, 84, 101] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 72 33 = [12, 22, 84, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10421 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 75 125 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10422 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10424 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10426 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 74 33 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10433 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 75 125 74 5 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10435 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 75 125 66 37 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10439 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 75 125 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10531 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [391, 393, 395, 397, 399, 401, 403, 405] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 35629 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 401) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 403) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 405) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 2 from ⟨z,hi⟩)

theorem row10532 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [392, 394, 396, 398, 400, 402, 404, 406] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 35629 i j = true →
      (36 : Nat).testBit i.val ≠ (36 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (36 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 400) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 402) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 404) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 406) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)

theorem row10533 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 70 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10534 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10539 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [124, 134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 70 37 66 = [124, 134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10540 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [1, 11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 37 66 = [1, 11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10559 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [164, 175, 192, 209, 227] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 70 36 66 = [164, 175, 192, 209, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10560 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [41, 52, 69, 86, 104] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 36 66 = [41, 52, 69, 86, 104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10629 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10630 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10631 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10632 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10634 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10636 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10637 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10638 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10641 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10643 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 37 66 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10644 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 37 66 = [11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10648 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10651 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 78 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10769 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 86 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10770 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10771 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 86 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10772 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10773 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 86 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10774 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10781 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [124, 144] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 86 37 66 = [124, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10815 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [164, 175, 192, 227] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 86 36 66 = [164, 175, 192, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10873 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 94 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10874 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10875 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 94 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10876 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10878 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 37 66 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10879 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 94 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10882 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10887 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 94 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10899 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 94 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10900 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 36 74 = [41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11001 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 102 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11002 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11007 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 102 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11008 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11013 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 102 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11014 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11103 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11104 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11105 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 110 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11106 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11113 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 110 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11114 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11130 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11131 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 110 17 74 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11265 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 118 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11266 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11267 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 118 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11268 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11269 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 118 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11270 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11377 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 71 126 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11378 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11379 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 71 126 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11380 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11489 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [407, 409, 411, 413, 415, 417, 419, 421] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 407) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 409) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 411) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 413) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 415) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 417) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 419) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 421) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)

theorem row11490 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [408, 410, 412, 414, 416, 418, 420, 422] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 408) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 410) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 412) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 414) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 416) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 418) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 420) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 422) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row11501 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 69 74 5 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11502 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11503 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 69 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11504 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11598 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11603 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 77 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11604 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11605 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 77 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11606 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11702 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11711 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 85 74 5 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11712 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11713 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 85 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11714 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11841 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 93 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11842 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11843 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 93 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11844 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11941 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 101 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11942 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 101 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11943 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 101 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11944 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 101 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12089 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 109 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12090 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12092 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12106 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12233 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 117 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12234 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12236 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12247 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 117 66 37 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12248 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 66 37 = [11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12384 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12391 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [124, 134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 71 125 66 37 = [124, 134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12392 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [1, 11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 66 37 = [1, 11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12481 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [423, 425, 427, 429, 431, 433, 435, 437] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 423) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 425) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 427) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 429) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 2 from ⟨z,hi⟩)

theorem row12482 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [424, 426, 428, 430, 432, 434, 436, 438] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 424) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 426) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 428) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 430) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 2 from ⟨z,hi⟩)

theorem row12487 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 56 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12488 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12591 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 58 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12592 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12729 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 60 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12730 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12737 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 60 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12738 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12825 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 121 62 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12826 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12933 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 120 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12934 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12941 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 120 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12942 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12953 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 120 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13059 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 122 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13061 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 122 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13062 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13074 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13104 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13239 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 124 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13240 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13249 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 124 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13250 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13377 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 57 126 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13381 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 57 126 49 72 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13384 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13385 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 57 126 49 10 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13386 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 49 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13392 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13489 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [439, 441, 443, 445, 447, 449, 451, 453] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 35629 i j = true →
      (66 : Nat).testBit i.val ≠ (66 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (66 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)

theorem row13490 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [440, 442, 444, 446, 448, 450, 452, 454] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 35629 i j = true →
      (66 : Nat).testBit i.val ≠ (66 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (66 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row13491 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 52 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13492 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13493 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 52 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13511 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [135, 136, 210, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 52 18 36 = [135, 136, 210, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13512 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [12, 13, 87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 18 36 = [12, 13, 87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13587 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 54 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13588 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13593 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 54 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13687 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 60 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13688 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13707 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [135, 136, 210, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 60 18 36 = [135, 136, 210, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13708 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [12, 13, 87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 18 36 = [12, 13, 87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13783 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 62 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13784 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13795 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 117 62 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13798 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13943 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 116 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13944 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13966 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14009 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [134, 135, 136, 209, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 116 18 36 = [134, 135, 136, 209, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14063 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14064 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14065 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14066 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14067 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14068 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14069 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 37 18 = [135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14073 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [124, 144] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 37 66 = [124, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14080 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14111 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [210, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 118 36 18 = [210, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14181 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 124 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14182 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14183 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 124 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14184 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14191 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 124 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14192 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14211 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 124 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14214 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14263 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [134, 135, 136, 209, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 124 18 36 = [134, 135, 136, 209, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14311 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14313 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14314 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14317 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14325 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14326 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14329 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14330 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14335 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 5 74 = [127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14337 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 37 18 = [135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14341 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 37 72 = [135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14411 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [210, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 53 126 36 18 = [210, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14489 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [455, 457, 459, 461, 463, 465, 467, 469] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 35629 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)

theorem row14490 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [456, 458, 460, 462, 464, 466, 468, 470] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 35629 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 52) (i := 75) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 52) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 52) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 52) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 52) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 52) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 52) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 52) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)

theorem row14491 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 50 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14492 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14497 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 50 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14499 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 50 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14500 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14585 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 54 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14586 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14589 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 54 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14590 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14591 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 54 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14592 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14609 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [135, 136, 210, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 54 18 36 = [135, 136, 210, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14685 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 58 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14686 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14701 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 58 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14703 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 58 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14704 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14841 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 62 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14849 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 62 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14850 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14951 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 114 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14952 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14955 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 114 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14957 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 114 37 18 = [135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15079 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 118 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15080 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 118 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15085 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 118 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15091 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 118 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15207 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15209 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15213 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15215 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 33 74 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15221 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15222 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15225 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15233 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 122 37 18 = [135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15252 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15391 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 126 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15397 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15398 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15401 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 126 49 10 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15408 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15419 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 126 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15511 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [471, 473, 475, 477, 479, 481, 483, 485] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)

theorem row15512 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [472, 474, 476, 478, 480, 482, 484, 486] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 484) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 486) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)

theorem row15513 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 49 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15514 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15517 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 49 72 49 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15518 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 72 49 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15519 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 49 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15520 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15521 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 49 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15522 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15615 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 53 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15616 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15617 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 53 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15618 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15621 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 53 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15622 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15623 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 53 74 33 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15624 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 74 33 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15628 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 72 49 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15629 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 53 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15630 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15648 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15783 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 57 66 49 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15784 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15789 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 57 82 33 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15790 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 82 33 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15817 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [125, 146, 173, 225] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 57 80 33 = [125, 146, 173, 225] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15818 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [2, 23, 50, 102] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 80 33 = [2, 23, 50, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15883 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 61 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15884 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15885 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 61 82 33 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15887 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 61 82 36 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15888 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 82 36 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15893 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [124, 144] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 61 66 37 = [124, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15895 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [125, 146] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 115 61 80 37 = [125, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15896 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15900 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16005 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 113 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16006 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16007 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 113 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16008 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16013 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [188, 189, 190, 191] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 113 8 49 = [188, 189, 190, 191] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16117 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 117 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16118 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16135 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 117 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16136 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16139 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 117 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16140 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16159 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [188, 189, 190, 191] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 117 8 49 = [188, 189, 190, 191] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16287 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 121 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16288 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16293 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 121 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16294 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16303 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 121 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16306 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16401 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 125 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16402 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16403 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 125 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16407 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 51 125 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16408 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16424 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 18 37 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16509 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [487, 489, 491, 493, 495, 497, 499, 501] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 35629 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row16510 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [488, 490, 492, 494, 496, 498, 500, 502] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 35629 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 488) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row16511 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 44 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16517 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 44 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16518 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16613 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 46 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16614 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16615 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 125 46 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16725 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 60 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16726 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16804 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16813 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 109 62 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16937 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 108 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16938 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16967 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 108 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17073 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 110 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17083 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 61 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17084 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17231 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 124 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17232 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17233 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [125, 134, 146] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 124 37 80 = [125, 134, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17327 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 45 126 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17328 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17329 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 45 126 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17461 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [503, 505, 507, 509, 511, 513, 515, 517] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 507) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 515) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row17462 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [504, 506, 508, 510, 512, 514, 516, 518] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 506) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 508) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 44 1 from ⟨z,hi⟩)

theorem row17473 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 42 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17474 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17476 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17568 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17576 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17577 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 46 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17578 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17673 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 58 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17674 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17683 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 58 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17684 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17688 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17813 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 62 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17814 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17816 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17914 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17915 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 106 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17916 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17918 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17939 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 106 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18061 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 110 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18062 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18063 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [188] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 110 49 66 = [188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18067 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18070 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18072 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 49 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18075 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [124, 171] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 110 33 74 = [124, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18076 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 33 74 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18205 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 122 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18206 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18208 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18212 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18226 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 37 80 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18232 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 33 74 = [38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18233 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 122 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18355 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 43 126 33 82 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18356 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 534 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 33 82 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18363 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 43 126 33 74 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18364 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 534 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 33 74 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18453 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [519, 521, 523, 525, 527, 529, 531, 533] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 35629 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 527) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 529) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 531) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 533) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row18454 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [520, 522, 524, 526, 528, 530, 532, 534] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 35629 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 526) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 528) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 530) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 532) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 534) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 1 from ⟨z,hi⟩)

theorem row18455 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 41 82 33 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18456 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 82 33 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18461 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 41 74 33 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18462 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 74 33 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18483 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [135, 145, 190, 207, 224] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 41 72 33 = [135, 145, 190, 207, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18551 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 45 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18552 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18553 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 45 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18554 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18560 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 82 36 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18561 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 45 10 37 = [125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18569 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 45 72 37 = [135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18572 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18577 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 45 74 33 = [161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18578 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 74 33 = [38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18691 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18692 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18693 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [188] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 66 49 = [188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18694 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18695 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [190] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 72 49 = [190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18696 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 72 49 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18697 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18698 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18699 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18700 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18704 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 74 33 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18737 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [135, 145, 207, 224] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 57 72 33 = [135, 145, 207, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18795 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18796 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18797 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18799 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 74 33 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18800 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 33 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18802 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18805 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18806 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18807 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 10 37 = [125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18813 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 107 61 72 37 = [135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18818 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18822 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 36 = [41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18923 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 105 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18924 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18927 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 105 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18928 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18935 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 105 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19025 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 109 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19026 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19027 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 109 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19033 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 109 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19034 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19051 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 109 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19052 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19187 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 121 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19188 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19190 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19193 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 121 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19194 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19299 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 43 125 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19300 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19301 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 43 125 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19302 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19411 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [535, 537, 539, 541, 543, 545, 547, 549] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 535) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 537) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 539) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 541) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 543) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 545) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 547) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row19412 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [536, 538, 540, 542, 544, 546, 548, 550] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 536) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 538) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 540) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 542) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)

theorem row19413 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 38 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19414 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19415 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 38 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19416 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19424 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [12, 13, 87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 18 36 = [12, 13, 87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19430 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [12, 22, 71, 88, 106] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 72 36 = [12, 22, 71, 88, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19495 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 46 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19496 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19503 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 46 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19504 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19506 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19615 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 54 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19616 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19621 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 54 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19622 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 37 18 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19623 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 54 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19624 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19714 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19719 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 62 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19720 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19721 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 62 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19722 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 37 18 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19843 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 102 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19844 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19847 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 102 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19848 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 49 66 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19860 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [1, 11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 37 66 = [1, 11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19895 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [134, 135, 136, 209, 211, 212] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 102 18 36 = [134, 135, 136, 209, 211, 212] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19957 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 110 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19959 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 110 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19960 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19962 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19964 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 49 66 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19967 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19968 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19971 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 110 37 10 = [125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20119 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 118 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20120 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20124 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20130 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [1, 21] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 37 66 = [1, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20237 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 39 126 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20238 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20239 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 39 126 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20240 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20246 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20247 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 39 126 37 10 = [125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20347 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [551, 553, 555, 557, 559, 561, 563, 565] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 35629 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 555) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 557) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 559) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 561) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 563) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 565) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)

theorem row20348 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [552, 554, 556, 558, 560, 562, 564, 566] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 35629 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 556) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 558) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 560) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 562) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 564) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 566) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 1 from ⟨z,hi⟩)

theorem row20350 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 37 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20352 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 37 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20375 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 37 74 33 = [161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20466 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 45 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20467 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 45 82 33 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20470 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 45 82 36 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20576 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20585 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 53 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20586 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20721 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 103 61 66 49 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20722 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 61 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20730 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [1, 11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 61 66 37 = [1, 11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20818 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20831 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 101 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20832 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20834 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 18 37 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20953 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 109 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20954 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 109 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20962 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 109 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21089 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 117 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21090 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21094 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21217 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 39 125 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21218 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 125 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21220 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 125 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21285 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [567, 569, 571, 573, 575, 577, 579, 581] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 567) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 569) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 571) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 573) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 575) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 577) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 579) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 581) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 2 from ⟨z,hi⟩)

theorem row21286 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [568, 570, 572, 574, 576, 578, 580, 582] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 35629 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 568) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 570) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 572) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 574) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 576) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 578) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 580) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 582) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 2 from ⟨z,hi⟩)

theorem row22161 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 26 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22162 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 600 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 26 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22255 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 30 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22256 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22329 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 58 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22330 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22460 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22467 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [127, 161, 179] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 62 74 48 = [127, 161, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22468 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [4, 38, 56] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 74 48 = [4, 38, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22580 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 90 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22601 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [127, 179] := by
  intro hv
  have hr : Selector.realizes t A B 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 90 48 74 = [127, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22602 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 90 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22726 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 49 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22731 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [127, 179] := by
  intro hv
  have hr : Selector.realizes t A B 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 94 48 74 = [127, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22732 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [4, 56] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 48 74 = [4, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22837 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 122 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22838 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22858 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22973 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 27 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22974 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 614 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22998 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 614 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 17 74 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23085 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [599, 601, 603, 605, 607, 609, 611, 613] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 35629 i j = true →
      (100 : Nat).testBit i.val ≠ (100 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 26) :=
    ⟨by decide,fun i => (100 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 26).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 26 →
      (univ \ Joint.decode 26).min' (by decide) ∈ J →
      ∃ i ∈ ([101, 97, 69, 65, 37, 33, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 599) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 601) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 603) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 605) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 607) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 609) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 611) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 613) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 1 from ⟨z,hi⟩)

theorem row23086 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [600, 602, 604, 606, 608, 610, 612, 614] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 35629 i j = true →
      (100 : Nat).testBit i.val ≠ (100 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 26) :=
    ⟨by decide,fun i => (100 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 26).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 26 →
      (univ \ Joint.decode 26).min' (by decide) ∈ J →
      ∃ i ∈ ([101, 97, 69, 65, 37, 33, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 600) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 602) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 604) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 606) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 608) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 610) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 612) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 614) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 1 from ⟨z,hi⟩)

theorem row23093 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 25 74 17 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23094 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 616 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 25 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23175 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 617 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 123 123 29 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23176 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23180 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23261 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 57 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23266 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 72 49 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23267 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 57 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23268 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23369 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 621 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 61 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23371 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 621 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 123 91 61 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23372 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 622 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 622) (rev := true) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 61 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23521 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 89 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23522 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 89 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23523 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [124, 135, 145] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 89 37 72 = [124, 135, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23619 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 625 → positive (val t A B rest) [161, 190] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 123 59 93 49 72 = [161, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23620 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 626 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23771 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 627 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 121 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23772 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 628 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23871 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 27 125 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23897 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 123 27 125 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23898 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23997 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [615, 617, 619, 621, 623, 625, 627, 629] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 35629 i j = true →
      (100 : Nat).testBit i.val ≠ (100 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (100 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 615) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 617) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 619) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 621) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 623) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 625) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 627) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 629) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)

theorem row23998 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [616, 618, 620, 622, 624, 626, 628, 630] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 35629 i j = true →
      (100 : Nat).testBit i.val ≠ (100 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (100 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 616) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 618) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 620) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 622) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 622) (rev := true) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 624) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 626) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 628) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 630) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 2 from ⟨z,hi⟩)

theorem row24000 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 22 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24005 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 22 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24006 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 22 37 18 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24087 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 30 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24089 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 30 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24090 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 30 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24173 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 22) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 54 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24174 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 22) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 54 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24269 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 62 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24270 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 62 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24403 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 86 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24404 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 86 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24408 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 86 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24511 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 94 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24513 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 94 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24514 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 94 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24528 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 94 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24664 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 118 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24681 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 118 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24682 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 118 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24781 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 23 126 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24782 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24807 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 23 126 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24808 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24909 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [631, 633, 635, 637, 639, 641, 643, 645] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 35629 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 22) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 22).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 22 →
      (univ \ Joint.decode 22).min' (by decide) ∈ J →
      ∃ i ∈ ([105, 97, 73, 65, 41, 33, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 631) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 22) (i := 105) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 22) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 22) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 22) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 22) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 22) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 645) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 22) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 1 from ⟨z,hi⟩)

theorem row24910 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [632, 634, 636, 638, 640, 642, 644, 646] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 35629 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 22) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 22).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 22 →
      (univ \ Joint.decode 22).min' (by decide) ∈ J →
      ∃ i ∈ ([105, 97, 73, 65, 41, 33, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 632) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 22) (i := 105) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 22) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 22) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 22) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 22) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 646) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 22) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 1 from ⟨z,hi⟩)

theorem row24912 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 21 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24928 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 21 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25024 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 29 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25096 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 21) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 53 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25124 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 21) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 53 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25250 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 61 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25262 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 61 80 37 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25372 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 85 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25510 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 93 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25606 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25624 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25626 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 18 37 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25628 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25742 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 125 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25744 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 125 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25854 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [648, 650, 652, 654, 656, 658, 660, 662] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 21, ∀ j ∉ Joint.decode 21, Census.bit 35629 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 21) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 21).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 21 →
      (univ \ Joint.decode 21).min' (by decide) ∈ J →
      ∃ i ∈ ([106, 98, 74, 66, 42, 34, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 648) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 21) (i := 106) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 106 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 650) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 21) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 652) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 21) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 654) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 21) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 656) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 21) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 658) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 21) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 660) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 21) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 662) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 21) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 2 from ⟨z,hi⟩)

theorem row25855 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 19 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25873 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 19 74 17 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25874 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25969 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 665 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 123 119 27 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25970 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26079 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 51 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26085 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 51 10 49 = [162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26086 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26183 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 669 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 59 66 49 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26184 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [38, 65] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 66 49 = [38, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26187 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 669 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 123 87 59 82 33 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26323 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 671 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 83 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26324 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 672 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26427 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 91 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26433 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 55 91 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26436 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 674 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26581 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 675 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 115 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26582 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 676 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26689 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 123 23 123 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26709 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 123 23 123 17 74 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26710 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 17 74 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26817 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [663, 665, 667, 669, 671, 673, 675, 677] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 35629 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 663) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 665) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 667) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 669) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 671) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 673) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 675) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 677) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row26818 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [664, 666, 668, 670, 672, 674, 676, 678] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 35629 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 664) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 666) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 668) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 670) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 672) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 674) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 676) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 678) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row26825 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 14 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26827 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 14 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26828 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26838 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [41, 43, 52, 54, 55] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 36 10 = [41, 43, 52, 54, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26902 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26911 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 30 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26912 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26987 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [134, 209] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 46 82 36 = [134, 209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26988 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [11, 86] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 82 36 = [11, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26993 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 46 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26994 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27095 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [124, 164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 62 74 36 = [124, 164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27096 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [1, 41, 52] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 74 36 = [1, 41, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27202 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 688 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 688) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27203 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 687 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 78 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27223 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 687 → positive (val t A B rest) [164, 175] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 78 36 74 = [164, 175] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27329 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 689 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 689) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 94 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27330 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 690 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 690) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27447 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 691 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 691) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 110 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27448 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 692 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 692) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27472 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 692 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 692) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27587 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 693 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 693) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 126 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27588 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 694 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 694) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27589 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 693 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 693) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 126 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27590 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 694 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 694) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27679 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [679, 681, 683, 685, 687, 689, 691, 693] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 679) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 681) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 683) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 685) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 687) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 689) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 689) (rev := false) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 691) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 691) (rev := false) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 693) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 693) (rev := false) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)

theorem row27680 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [680, 682, 684, 686, 688, 690, 692, 694] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 680) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 682) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 684) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 686) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 688) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 688) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 690) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 690) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 692) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 692) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 694) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 694) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row27688 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 696 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 696) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27774 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 698 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 698) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27850 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 700 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 700) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27852 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 700 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 700) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row27976 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 702 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 702) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28098 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 704 → positive (val t A B rest) [38, 67] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 704) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 49 72 = [38, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28204 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 706 → positive (val t A B rest) [1, 12, 22] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 706) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 37 72 = [1, 12, 22] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28206 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 706 → positive (val t A B rest) [2, 11, 23] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 706) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 37 80 = [2, 11, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28312 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 708 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 708) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 18 100 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28334 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 708 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 708) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28454 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28542 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [696, 698, 700, 702, 704, 706, 708, 710] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 696) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 696) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 698) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 698) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 700) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 700) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 702) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 702) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 704) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 704) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 706) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 706) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 708) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 708) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 710) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row28549 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 11 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28550 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28551 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 11 49 10 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28552 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 49 10 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28625 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 27 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28626 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28627 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 27 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28628 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28645 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 27 37 10 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28646 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 37 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28649 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 27 74 17 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28650 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 74 17 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28745 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [134, 205] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 43 82 33 = [134, 205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28746 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [11, 82] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 82 33 = [11, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28751 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [124, 161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 43 74 33 = [124, 161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28752 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [1, 38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 74 33 = [1, 38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28756 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [21, 65, 99] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 66 33 = [21, 65, 99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28853 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 59 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28854 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 74 49 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28855 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [188] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 59 66 49 = [188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28856 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [65] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 66 49 = [65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28858 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 72 49 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28860 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 10 49 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28861 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 59 74 17 = [164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28864 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [1, 48] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 74 33 = [1, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28969 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 75 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28970 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28971 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 75 49 74 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28972 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 49 74 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28973 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [171] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 75 33 74 = [171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28974 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 33 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28978 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [67] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 49 72 = [67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row28983 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 75 37 66 = [134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28984 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 37 66 = [11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29067 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 91 37 74 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29068 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 37 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29069 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 91 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29070 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29073 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 91 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29074 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 33 82 = [82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29075 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [209] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 91 36 82 = [209] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29076 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 36 82 = [86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29080 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29088 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 37 80 = [2, 23] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29089 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [161, 171] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 91 33 74 = [161, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29090 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [38, 48] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 33 74 = [38, 48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29191 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 107 17 104 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29192 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 17 104 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29201 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 107 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29202 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29203 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [161, 164, 167] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 107 17 74 = [161, 164, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29204 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [38, 41, 44] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 17 74 = [38, 41, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29317 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 725 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 123 5 74 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29318 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 726 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 726) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29319 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 725 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 123 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29323 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 725 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 123 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29324 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 726 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 726) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29417 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [711, 713, 715, 717, 719, 721, 723, 725] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 711) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 713) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 715) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 717) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 719) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 721) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 723) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 725) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row29418 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [712, 714, 716, 718, 720, 722, 724, 726] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 712) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 714) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 716) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 718) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 720) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 722) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 724) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 726) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 726) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

theorem row29425 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 727 → positive (val t A B rest) [124, 127, 130] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 7 74 5 = [124, 127, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29426 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 728 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 728) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29427 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 727 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 123 127 7 82 5 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29428 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 728 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 728) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 82 5 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29501 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 729 → positive (val t A B rest) [198] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 23 104 17 = [198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29502 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 730 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 730) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 17 = [75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29503 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 729 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 23 100 18 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29504 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 730 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 730) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 100 18 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29522 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 730 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 730) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29523 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 729 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 123 111 23 37 18 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29524 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 730 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 730) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 37 18 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29622 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 732 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 732) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29623 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 731 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 731) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 39 82 37 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29624 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 732 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 732) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 82 37 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29631 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 731 → positive (val t A B rest) [125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 731) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 123 95 39 10 37 = [125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29719 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 733 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 55 74 37 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29720 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 734 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 734) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 74 37 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29721 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 733 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 123 79 55 74 49 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29843 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [161, 188] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 71 49 66 = [161, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29849 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [124, 134, 144] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 71 37 66 = [124, 134, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29850 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 736 → positive (val t A B rest) [1, 11, 21] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 736) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 37 66 = [1, 11, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29853 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [171, 205, 222] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 123 63 71 33 66 = [171, 205, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29951 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 737 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 87 37 82 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29952 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 738 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 738) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 37 82 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row29953 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 737 → positive (val t A B rest) [205] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 87 33 82 = [205] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29961 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 737 → positive (val t A B rest) [124, 144] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 123 47 87 37 66 = [124, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30067 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 739 → positive (val t A B rest) [210] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 103 18 100 = [210] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30077 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 739 → positive (val t A B rest) [124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 103 10 37 = [124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30078 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 740 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 740) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30079 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 739 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 123 31 103 18 37 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30080 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 740 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 740) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 18 37 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30195 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 741 → positive (val t A B rest) [134, 137, 140] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 119 5 82 = [134, 137, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30196 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 742 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 742) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30197 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 741 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 123 15 119 10 49 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30198 (agree : Realizes G t 35629) (rest : Nat → Prop) :
    val t A B rest 742 → positive (val t A B rest) [38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 742) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 49 = [38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30293 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [727, 729, 731, 733, 735, 737, 739, 741] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 727) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 729) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 731) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 731) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 733) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 735) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 737) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 739) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 741) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row30294 (agree : Realizes G t 35629) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [728, 730, 732, 734, 736, 738, 740, 742] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35629 i j = true →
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
  · refine positive_of_mem (i := 728) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 728) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 730) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 730) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 732) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 732) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 734) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 734) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 736) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 736) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 738) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 738) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 740) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 740) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 742) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 742) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach35629
