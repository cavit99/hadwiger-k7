import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic39597
namespace Section6Pilot.Attach39597
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask39597 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[21, 74, 32], [21, 10, 96], [21, 10, 32, 64], [5, 74, 48], [5, 10, 112], [5, 10, 48, 64], [5, 74, 16, 32], [5, 10, 80, 32], [5, 10, 16, 96], [5, 10, 16, 32, 64], [21, 66, 40], [21, 2, 104], [21, 2, 40, 64], [21, 66, 8, 32], [21, 2, 72, 32], [21, 2, 8, 96], [21, 2, 8, 32, 64], [5, 66, 40, 16], [5, 2, 104, 16], [5, 2, 40, 80], [5, 2, 40, 16, 64], [5, 66, 8, 48], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 66, 8, 16, 32], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [49, 74, 4], [49, 10, 68], [49, 10, 4, 64], [17, 74, 4, 32], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [33, 74, 20], [33, 10, 84], [33, 10, 20, 64], [1, 74, 20, 32], [1, 10, 84, 32], [1, 10, 20, 96], [1, 10, 20, 32, 64], [33, 74, 4, 16], [33, 10, 68, 16], [33, 10, 4, 80], [33, 10, 4, 16, 64], [1, 74, 4, 48], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 74, 4, 16, 32], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [49, 66, 4, 8], [49, 2, 68, 8], [49, 2, 4, 72], [49, 2, 4, 8, 64], [17, 66, 4, 40], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 66, 4, 8, 32], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [33, 66, 20, 8], [33, 2, 84, 8], [33, 2, 20, 72], [33, 2, 20, 8, 64], [1, 66, 20, 40], [1, 2, 84, 40], [1, 2, 20, 104], [1, 2, 20, 40, 64], [1, 66, 20, 8, 32], [1, 2, 84, 8, 32], [1, 2, 20, 72, 32], [1, 2, 20, 8, 96], [1, 2, 20, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 207 => some ⟨false,112,15⟩
  | 208 => some ⟨true,112,15⟩
  | 209 => some ⟨false,112,13⟩
  | 210 => some ⟨true,112,13⟩
  | 211 => some ⟨false,112,11⟩
  | 212 => some ⟨true,112,11⟩
  | 213 => some ⟨false,112,9⟩
  | 214 => some ⟨true,112,9⟩
  | 215 => some ⟨false,112,7⟩
  | 216 => some ⟨true,112,7⟩
  | 217 => some ⟨false,112,5⟩
  | 218 => some ⟨true,112,5⟩
  | 219 => some ⟨false,112,3⟩
  | 220 => some ⟨true,112,3⟩
  | 221 => some ⟨false,112,1⟩
  | 222 => some ⟨true,112,1⟩
  | 223 => some ⟨false,104,23⟩
  | 224 => some ⟨true,104,23⟩
  | 225 => some ⟨false,104,21⟩
  | 226 => some ⟨true,104,21⟩
  | 227 => some ⟨false,104,19⟩
  | 228 => some ⟨true,104,19⟩
  | 229 => some ⟨false,104,17⟩
  | 230 => some ⟨true,104,17⟩
  | 231 => some ⟨false,104,7⟩
  | 232 => some ⟨true,104,7⟩
  | 233 => some ⟨false,104,5⟩
  | 234 => some ⟨true,104,5⟩
  | 235 => some ⟨false,104,3⟩
  | 236 => some ⟨true,104,3⟩
  | 237 => some ⟨false,104,1⟩
  | 238 => some ⟨true,104,1⟩
  | 239 => some ⟨false,100,27⟩
  | 240 => some ⟨true,100,27⟩
  | 241 => some ⟨false,100,25⟩
  | 242 => some ⟨true,100,25⟩
  | 243 => some ⟨false,100,19⟩
  | 244 => some ⟨true,100,19⟩
  | 245 => some ⟨false,100,17⟩
  | 246 => some ⟨true,100,17⟩
  | 247 => some ⟨false,100,11⟩
  | 248 => some ⟨true,100,11⟩
  | 249 => some ⟨false,100,9⟩
  | 250 => some ⟨true,100,9⟩
  | 251 => some ⟨false,100,3⟩
  | 252 => some ⟨true,100,3⟩
  | 253 => some ⟨false,100,1⟩
  | 254 => some ⟨true,100,1⟩
  | 255 => some ⟨false,98,29⟩
  | 256 => some ⟨true,98,29⟩
  | 257 => some ⟨false,98,25⟩
  | 258 => some ⟨true,98,25⟩
  | 259 => some ⟨false,98,21⟩
  | 260 => some ⟨true,98,21⟩
  | 261 => some ⟨false,98,17⟩
  | 262 => some ⟨true,98,17⟩
  | 263 => some ⟨false,98,13⟩
  | 264 => some ⟨true,98,13⟩
  | 265 => some ⟨false,98,9⟩
  | 266 => some ⟨true,98,9⟩
  | 267 => some ⟨false,98,5⟩
  | 268 => some ⟨true,98,5⟩
  | 269 => some ⟨false,98,1⟩
  | 270 => some ⟨true,98,1⟩
  | 271 => some ⟨false,97,30⟩
  | 272 => some ⟨true,97,30⟩
  | 273 => some ⟨false,97,26⟩
  | 274 => some ⟨true,97,26⟩
  | 275 => some ⟨false,97,22⟩
  | 276 => some ⟨true,97,22⟩
  | 277 => some ⟨false,97,18⟩
  | 278 => some ⟨true,97,18⟩
  | 279 => some ⟨false,97,14⟩
  | 280 => some ⟨true,97,14⟩
  | 281 => some ⟨false,97,10⟩
  | 282 => some ⟨true,97,10⟩
  | 283 => some ⟨false,97,6⟩
  | 284 => some ⟨true,97,6⟩
  | 285 => some ⟨false,97,2⟩
  | 286 => some ⟨true,97,2⟩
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
  | 319 => some ⟨false,76,51⟩
  | 320 => some ⟨true,76,51⟩
  | 321 => some ⟨false,76,49⟩
  | 322 => some ⟨true,76,49⟩
  | 323 => some ⟨false,76,35⟩
  | 324 => some ⟨true,76,35⟩
  | 325 => some ⟨false,76,33⟩
  | 326 => some ⟨true,76,33⟩
  | 327 => some ⟨false,76,19⟩
  | 328 => some ⟨true,76,19⟩
  | 329 => some ⟨false,76,17⟩
  | 330 => some ⟨true,76,17⟩
  | 331 => some ⟨false,76,3⟩
  | 332 => some ⟨true,76,3⟩
  | 333 => some ⟨false,76,1⟩
  | 334 => some ⟨true,76,1⟩
  | 335 => some ⟨false,74,53⟩
  | 336 => some ⟨true,74,53⟩
  | 337 => some ⟨false,74,49⟩
  | 338 => some ⟨true,74,49⟩
  | 339 => some ⟨false,74,37⟩
  | 340 => some ⟨true,74,37⟩
  | 341 => some ⟨false,74,33⟩
  | 342 => some ⟨true,74,33⟩
  | 343 => some ⟨false,74,21⟩
  | 344 => some ⟨true,74,21⟩
  | 345 => some ⟨false,74,17⟩
  | 346 => some ⟨true,74,17⟩
  | 347 => some ⟨false,74,5⟩
  | 348 => some ⟨true,74,5⟩
  | 349 => some ⟨false,74,1⟩
  | 350 => some ⟨true,74,1⟩
  | 351 => some ⟨false,70,57⟩
  | 352 => some ⟨true,70,57⟩
  | 353 => some ⟨false,70,49⟩
  | 354 => some ⟨true,70,49⟩
  | 355 => some ⟨false,70,41⟩
  | 356 => some ⟨true,70,41⟩
  | 357 => some ⟨false,70,33⟩
  | 358 => some ⟨true,70,33⟩
  | 359 => some ⟨false,70,25⟩
  | 360 => some ⟨true,70,25⟩
  | 361 => some ⟨false,70,17⟩
  | 362 => some ⟨true,70,17⟩
  | 363 => some ⟨false,70,9⟩
  | 364 => some ⟨true,70,9⟩
  | 365 => some ⟨false,70,1⟩
  | 366 => some ⟨true,70,1⟩
  | 367 => some ⟨false,69,58⟩
  | 368 => some ⟨true,69,58⟩
  | 369 => some ⟨false,69,50⟩
  | 370 => some ⟨true,69,50⟩
  | 371 => some ⟨false,69,42⟩
  | 372 => some ⟨true,69,42⟩
  | 373 => some ⟨false,69,34⟩
  | 374 => some ⟨true,69,34⟩
  | 375 => some ⟨false,69,26⟩
  | 376 => some ⟨true,69,26⟩
  | 377 => some ⟨false,69,18⟩
  | 378 => some ⟨true,69,18⟩
  | 379 => some ⟨false,69,10⟩
  | 380 => some ⟨true,69,10⟩
  | 381 => some ⟨false,69,2⟩
  | 382 => some ⟨true,69,2⟩
  | 383 => some ⟨false,67,60⟩
  | 384 => some ⟨true,67,60⟩
  | 385 => some ⟨false,67,52⟩
  | 386 => some ⟨true,67,52⟩
  | 387 => some ⟨false,67,44⟩
  | 388 => some ⟨true,67,44⟩
  | 389 => some ⟨false,67,36⟩
  | 390 => some ⟨true,67,36⟩
  | 391 => some ⟨false,67,28⟩
  | 392 => some ⟨true,67,28⟩
  | 393 => some ⟨false,67,20⟩
  | 394 => some ⟨true,67,20⟩
  | 395 => some ⟨false,67,12⟩
  | 396 => some ⟨true,67,12⟩
  | 397 => some ⟨false,67,4⟩
  | 398 => some ⟨true,67,4⟩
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
  | 527 => some ⟨false,37,90⟩
  | 528 => some ⟨true,37,90⟩
  | 529 => some ⟨false,37,82⟩
  | 530 => some ⟨true,37,82⟩
  | 531 => some ⟨false,37,74⟩
  | 532 => some ⟨true,37,74⟩
  | 533 => some ⟨false,37,66⟩
  | 534 => some ⟨true,37,66⟩
  | 535 => some ⟨false,37,26⟩
  | 536 => some ⟨true,37,26⟩
  | 537 => some ⟨false,37,18⟩
  | 538 => some ⟨true,37,18⟩
  | 539 => some ⟨false,37,10⟩
  | 540 => some ⟨true,37,10⟩
  | 541 => some ⟨false,37,2⟩
  | 542 => some ⟨true,37,2⟩
  | 543 => some ⟨false,35,92⟩
  | 544 => some ⟨true,35,92⟩
  | 545 => some ⟨false,35,84⟩
  | 546 => some ⟨true,35,84⟩
  | 547 => some ⟨false,35,76⟩
  | 548 => some ⟨true,35,76⟩
  | 549 => some ⟨false,35,68⟩
  | 550 => some ⟨true,35,68⟩
  | 551 => some ⟨false,35,28⟩
  | 552 => some ⟨true,35,28⟩
  | 553 => some ⟨false,35,20⟩
  | 554 => some ⟨true,35,20⟩
  | 555 => some ⟨false,35,12⟩
  | 556 => some ⟨true,35,12⟩
  | 557 => some ⟨false,35,4⟩
  | 558 => some ⟨true,35,4⟩
  | 559 => some ⟨false,28,99⟩
  | 560 => some ⟨true,28,99⟩
  | 561 => some ⟨false,28,97⟩
  | 562 => some ⟨true,28,97⟩
  | 563 => some ⟨false,28,67⟩
  | 564 => some ⟨true,28,67⟩
  | 565 => some ⟨false,28,65⟩
  | 566 => some ⟨true,28,65⟩
  | 567 => some ⟨false,28,35⟩
  | 568 => some ⟨true,28,35⟩
  | 569 => some ⟨false,28,33⟩
  | 570 => some ⟨true,28,33⟩
  | 571 => some ⟨false,28,3⟩
  | 572 => some ⟨true,28,3⟩
  | 573 => some ⟨false,28,1⟩
  | 574 => some ⟨true,28,1⟩
  | 575 => some ⟨false,26,101⟩
  | 576 => some ⟨true,26,101⟩
  | 577 => some ⟨false,26,97⟩
  | 578 => some ⟨true,26,97⟩
  | 579 => some ⟨false,26,69⟩
  | 580 => some ⟨true,26,69⟩
  | 581 => some ⟨false,26,65⟩
  | 582 => some ⟨true,26,65⟩
  | 583 => some ⟨false,26,37⟩
  | 584 => some ⟨true,26,37⟩
  | 585 => some ⟨false,26,33⟩
  | 586 => some ⟨true,26,33⟩
  | 587 => some ⟨false,26,5⟩
  | 588 => some ⟨true,26,5⟩
  | 589 => some ⟨false,26,1⟩
  | 590 => some ⟨true,26,1⟩
  | 591 => some ⟨false,22,105⟩
  | 592 => some ⟨true,22,105⟩
  | 593 => some ⟨false,22,97⟩
  | 594 => some ⟨true,22,97⟩
  | 595 => some ⟨false,22,73⟩
  | 596 => some ⟨true,22,73⟩
  | 597 => some ⟨false,22,65⟩
  | 598 => some ⟨true,22,65⟩
  | 599 => some ⟨false,22,41⟩
  | 600 => some ⟨true,22,41⟩
  | 601 => some ⟨false,22,33⟩
  | 602 => some ⟨true,22,33⟩
  | 603 => some ⟨false,22,9⟩
  | 604 => some ⟨true,22,9⟩
  | 605 => some ⟨false,22,1⟩
  | 606 => some ⟨true,22,1⟩
  | 607 => some ⟨false,21,106⟩
  | 608 => some ⟨true,21,106⟩
  | 609 => some ⟨false,21,98⟩
  | 610 => some ⟨true,21,98⟩
  | 611 => some ⟨false,21,74⟩
  | 612 => some ⟨true,21,74⟩
  | 613 => some ⟨false,21,66⟩
  | 614 => some ⟨true,21,66⟩
  | 615 => some ⟨false,21,42⟩
  | 616 => some ⟨true,21,42⟩
  | 617 => some ⟨false,21,34⟩
  | 618 => some ⟨true,21,34⟩
  | 619 => some ⟨false,21,10⟩
  | 620 => some ⟨true,21,10⟩
  | 621 => some ⟨false,21,2⟩
  | 622 => some ⟨true,21,2⟩
  | 623 => some ⟨false,19,108⟩
  | 624 => some ⟨true,19,108⟩
  | 625 => some ⟨false,19,100⟩
  | 626 => some ⟨true,19,100⟩
  | 627 => some ⟨false,19,76⟩
  | 628 => some ⟨true,19,76⟩
  | 629 => some ⟨false,19,68⟩
  | 630 => some ⟨true,19,68⟩
  | 631 => some ⟨false,19,44⟩
  | 632 => some ⟨true,19,44⟩
  | 633 => some ⟨false,19,36⟩
  | 634 => some ⟨true,19,36⟩
  | 635 => some ⟨false,19,12⟩
  | 636 => some ⟨true,19,12⟩
  | 637 => some ⟨false,19,4⟩
  | 638 => some ⟨true,19,4⟩
  | 639 => some ⟨false,14,113⟩
  | 640 => some ⟨true,14,113⟩
  | 641 => some ⟨false,14,97⟩
  | 642 => some ⟨true,14,97⟩
  | 643 => some ⟨false,14,81⟩
  | 644 => some ⟨true,14,81⟩
  | 645 => some ⟨false,14,65⟩
  | 646 => some ⟨true,14,65⟩
  | 647 => some ⟨false,14,49⟩
  | 648 => some ⟨true,14,49⟩
  | 649 => some ⟨false,14,33⟩
  | 650 => some ⟨true,14,33⟩
  | 651 => some ⟨false,14,17⟩
  | 652 => some ⟨true,14,17⟩
  | 653 => some ⟨false,14,1⟩
  | 654 => some ⟨true,14,1⟩
  | 655 => some ⟨false,13,114⟩
  | 656 => some ⟨true,13,114⟩
  | 657 => some ⟨false,13,98⟩
  | 658 => some ⟨true,13,98⟩
  | 659 => some ⟨false,13,82⟩
  | 660 => some ⟨true,13,82⟩
  | 661 => some ⟨false,13,66⟩
  | 662 => some ⟨true,13,66⟩
  | 663 => some ⟨false,13,50⟩
  | 664 => some ⟨true,13,50⟩
  | 665 => some ⟨false,13,34⟩
  | 666 => some ⟨true,13,34⟩
  | 667 => some ⟨false,13,18⟩
  | 668 => some ⟨true,13,18⟩
  | 669 => some ⟨false,13,2⟩
  | 670 => some ⟨true,13,2⟩
  | 671 => some ⟨false,11,116⟩
  | 672 => some ⟨true,11,116⟩
  | 673 => some ⟨false,11,100⟩
  | 674 => some ⟨true,11,100⟩
  | 675 => some ⟨false,11,84⟩
  | 676 => some ⟨true,11,84⟩
  | 677 => some ⟨false,11,68⟩
  | 678 => some ⟨true,11,68⟩
  | 679 => some ⟨false,11,52⟩
  | 680 => some ⟨true,11,52⟩
  | 681 => some ⟨false,11,36⟩
  | 682 => some ⟨true,11,36⟩
  | 683 => some ⟨false,11,20⟩
  | 684 => some ⟨true,11,20⟩
  | 685 => some ⟨false,11,4⟩
  | 686 => some ⟨true,11,4⟩
  | 687 => some ⟨false,7,120⟩
  | 688 => some ⟨true,7,120⟩
  | 689 => some ⟨false,7,104⟩
  | 690 => some ⟨true,7,104⟩
  | 691 => some ⟨false,7,88⟩
  | 692 => some ⟨true,7,88⟩
  | 693 => some ⟨false,7,72⟩
  | 694 => some ⟨true,7,72⟩
  | 695 => some ⟨false,7,56⟩
  | 696 => some ⟨true,7,56⟩
  | 697 => some ⟨false,7,40⟩
  | 698 => some ⟨true,7,40⟩
  | 699 => some ⟨false,7,24⟩
  | 700 => some ⟨true,7,24⟩
  | 701 => some ⟨false,7,8⟩
  | 702 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 103, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row495 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 112 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row496 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row500 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [43, 77, 82] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 20 96 = [43, 77, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row567 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 114 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row568 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row571 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 114 21 66 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row584 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [43, 77, 82] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 20 96 = [43, 77, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row593 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [107, 125, 152, 197] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 114 48 66 = [107, 125, 152, 197] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row614 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [4, 23, 31, 49, 60, 96] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 72 48 = [4, 23, 31, 49, 60, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row663 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 116 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row664 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row673 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 116 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row674 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row693 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 116 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row694 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row775 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 118 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row776 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row783 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 118 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row784 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row869 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 120 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row875 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 120 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row876 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row877 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 120 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row881 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 120 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row882 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row898 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [43, 82] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 20 96 = [43, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row983 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 122 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row984 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row987 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 122 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1000 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1001 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 122 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1027 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 122 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1028 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [4, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 48 74 = [4, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1042 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [43, 82] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 20 96 = [43, 82] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1165 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 124 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1166 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1193 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [107, 126, 152, 199] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 124 48 72 = [107, 126, 152, 199] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1257 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 113 126 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1258 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1262 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 49 72 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1269 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 113 126 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1270 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [4, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 48 74 = [4, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1367 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [207, 209, 211, 213, 215, 217, 219, 221] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1368 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [208, 210, 212, 214, 216, 218, 220, 222] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1369 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1371 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1372 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1375 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1376 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1377 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1378 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1381 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1382 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1385 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 104 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1386 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1410 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [38, 41, 73, 81] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 20 72 = [38, 41, 73, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1457 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1458 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1461 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1462 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1463 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1464 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1465 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1466 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1471 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [163] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 49 72 = [163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1472 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 49 72 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1473 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 17 104 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1477 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1478 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1479 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1480 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1483 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1495 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1500 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 33 74 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1501 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 106 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1502 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [4, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 48 74 = [4, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1623 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 108 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1624 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1625 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 108 17 104 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1626 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 17 104 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1646 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [38, 45, 73, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 33 72 = [38, 45, 73, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1648 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [4, 23, 49, 96] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 48 72 = [4, 23, 49, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1705 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 110 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1706 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1709 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [163] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 110 49 72 = [163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1710 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 72 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1716 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 33 74 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1717 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 110 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1718 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [4, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 48 74 = [4, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1811 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 120 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1812 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1823 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 120 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1824 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1827 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [167, 180, 194] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 120 4 104 = [167, 180, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1828 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [64, 77, 91] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 4 104 = [64, 77, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1860 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [1, 4, 7, 15, 23, 27] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 5 72 = [1, 4, 7, 15, 23, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1862 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [31, 38, 45, 60, 73, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 33 72 = [31, 38, 45, 60, 73, 86] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1923 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 122 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1924 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1929 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 122 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1930 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1935 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 122 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1936 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1943 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [167, 180, 194] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 122 4 104 = [167, 180, 194] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1944 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [64, 77, 91] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 4 104 = [64, 77, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1967 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [107, 126, 134, 152, 163, 199] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 122 72 48 = [107, 126, 134, 152, 163, 199] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2049 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 124 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2050 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2057 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 124 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2058 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2071 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 124 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2072 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2073 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 124 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2074 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2159 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 105 126 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2160 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2163 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 105 126 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2164 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2173 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 105 126 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2174 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2241 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [223, 225, 227, 229, 231, 233, 235, 237] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39597 i j = true →
      (21 : Nat).testBit i.val ≠ (21 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (21 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row2242 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [224, 226, 228, 230, 232, 234, 236, 238] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39597 i j = true →
      (21 : Nat).testBit i.val ≠ (21 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (21 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 230) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 232) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 234) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 236) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 238) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row2247 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [105, 115, 119] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 100 21 96 = [105, 115, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2248 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [2, 12, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 21 96 = [2, 12, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2319 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 102 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2320 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2327 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [105, 115, 119] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 102 21 96 = [105, 115, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2328 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [2, 12, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 21 96 = [2, 12, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2407 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 108 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2409 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 108 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2410 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2413 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 108 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2414 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2416 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2422 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2503 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 110 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2507 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 110 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2508 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2509 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 110 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2510 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2524 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2527 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 110 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2528 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2677 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 116 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2678 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2687 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 116 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2688 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2707 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 116 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2799 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 118 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2800 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2805 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 118 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2806 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2901 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 124 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2902 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3007 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 101 126 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3008 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3125 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [239, 241, 243, 245, 247, 249, 251, 253] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)

theorem row3126 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [240, 242, 244, 246, 248, 250, 252, 254] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 39597 i j = true →
      (17 : Nat).testBit i.val ≠ (17 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (17 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)

theorem row3127 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 98 29 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 98) (i := 29) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 98 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3128 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 98 29 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 98) (i := 29) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 98 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3211 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 98 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 98) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 102 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3212 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 98 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 98) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 102 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3289 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 106 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3297 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 106 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3302 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 106 49 66 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3311 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 106 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3315 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 106 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3455 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 98 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 98) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 110 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3458 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 98 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 98) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 110 49 66 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3565 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 98 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 98) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 114 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3566 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 98 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 98) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 114 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3649 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 118 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3650 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 118 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3657 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 118 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3658 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 118 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3672 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 118 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3673 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 118 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3674 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 118 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3759 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 122 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3760 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 122 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3765 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 122 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3771 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 122 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3883 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 99 126 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3884 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 99 126 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3963 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [255, 257, 259, 261, 263, 265, 267, 269] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 98, ∀ j ∉ Joint.decode 98, Census.bit 39597 i j = true →
      (21 : Nat).testBit i.val ≠ (21 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 98) :=
    ⟨by decide,fun i => (21 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 98).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 98 →
      (univ \ Joint.decode 98).min' (by decide) ∈ J →
      ∃ i ∈ ([29, 25, 21, 17, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 98) (i := 29) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 29 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 98) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 98) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 98) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 98) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 98) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 98) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 98) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 1 from ⟨z,hi⟩)

theorem row3964 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [256, 258, 260, 262, 264, 266, 268, 270] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 98, ∀ j ∉ Joint.decode 98, Census.bit 39597 i j = true →
      (21 : Nat).testBit i.val ≠ (21 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 98) :=
    ⟨by decide,fun i => (21 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 98).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 98 →
      (univ \ Joint.decode 98).min' (by decide) ∈ J →
      ∃ i ∈ ([29, 25, 21, 17, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 98) (i := 29) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 29 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 98) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 98) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 98) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 98) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 98) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 98) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 98) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 98 1 from ⟨z,hi⟩)

theorem row3969 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [105, 115, 119] := by
  intro hv
  have hr : Selector.realizes t A B 97 30 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 97) (i := 30) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 97 21 96 = [105, 115, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3971 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 97 30 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 97) (i := 30) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 97 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3972 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 97 30 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 97) (i := 30) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 97 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4043 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 101 104 5 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4059 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 101 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4060 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 101 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4161 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 105 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4163 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 105 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4178 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 105 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4209 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [141, 148, 176, 189] := by
  intro hv
  have hr : Selector.realizes t A B 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 105 33 72 = [141, 148, 176, 189] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4265 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 109 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4266 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 109 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4285 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [105, 119, 139, 172] := by
  intro hv
  have hr : Selector.realizes t A B 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 109 17 96 = [105, 119, 139, 172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4289 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [141, 148, 176, 189] := by
  intro hv
  have hr : Selector.realizes t A B 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 109 33 72 = [141, 148, 176, 189] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4359 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 113 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4362 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 113 66 49 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4371 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 113 74 33 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4485 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 117 104 5 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4487 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 117 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4492 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 117 66 49 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4521 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 117 74 33 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4657 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 121 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4661 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 121 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4662 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 121 66 49 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4681 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [141, 148, 174, 187] := by
  intro hv
  have hr : Selector.realizes t A B 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 121 66 33 = [141, 148, 174, 187] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4761 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 99 125 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4762 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 99 125 66 49 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4769 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [105, 115, 119] := by
  intro hv
  have hr : Selector.realizes t A B 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 99 125 96 21 = [105, 115, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4781 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [141, 148, 174, 187] := by
  intro hv
  have hr : Selector.realizes t A B 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 99 125 66 33 = [141, 148, 174, 187] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4853 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [271, 273, 275, 277, 279, 281, 283, 285] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 97, ∀ j ∉ Joint.decode 97, Census.bit 39597 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 97) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 97).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 97 →
      (univ \ Joint.decode 97).min' (by decide) ∈ J →
      ∃ i ∈ ([30, 26, 22, 18, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 97) (i := 30) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 30 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 97) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 97) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 97) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 97) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 97) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 97) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 285) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 97) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 2 from ⟨z,hi⟩)

theorem row4854 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [272, 274, 276, 278, 280, 282, 284, 286] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 97, ∀ j ∉ Joint.decode 97, Census.bit 39597 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 97) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 97).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 97 →
      (univ \ Joint.decode 97).min' (by decide) ∈ J →
      ∃ i ∈ ([30, 26, 22, 18, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 97) (i := 30) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 30 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 97) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 97) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 97) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 97) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 97) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 97) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 286) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 97) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 2 from ⟨z,hi⟩)

theorem row4855 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 84 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4856 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4863 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 84 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4864 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4879 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 84 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4880 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4945 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 86 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4946 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4953 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 86 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4954 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4967 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 86 21 66 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5049 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 92 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5050 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5059 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [104, 115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 92 21 72 = [104, 115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5060 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [1, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 21 72 = [1, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5082 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [38, 41, 73, 77, 81] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 20 72 = [38, 41, 73, 77, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5139 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 94 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5140 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5142 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5153 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 94 21 66 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5159 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 94 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5160 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5165 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 94 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5301 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 116 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5302 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5303 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 116 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5304 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5311 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [146, 180, 185] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 116 20 96 = [146, 180, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5333 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [114, 117, 174, 178, 182] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 116 66 20 = [114, 117, 174, 178, 182] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5389 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 118 21 66 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5390 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5391 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [105, 115, 119] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 118 21 96 = [105, 115, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5431 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [104, 115, 118, 141, 144, 176, 180, 184] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 118 72 20 = [104, 115, 118, 141, 144, 176, 180, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5432 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [1, 12, 15, 38, 41, 73, 77, 81] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 72 20 = [1, 12, 15, 38, 41, 73, 77, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5469 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 124 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5470 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5475 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 124 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5476 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5477 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 124 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5478 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5481 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 124 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5482 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5575 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5576 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5579 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5580 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5585 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5586 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5587 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5588 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5595 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 21 66 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5607 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 85 126 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5713 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [287, 289, 291, 293, 295, 297, 299, 301] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39597 i j = true →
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

theorem row5714 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [288, 290, 292, 294, 296, 298, 300, 302] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39597 i j = true →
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

theorem row5715 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 82 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5716 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5718 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5801 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 86 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5802 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5811 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 86 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5828 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5909 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 90 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5912 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5913 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [137] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 90 17 74 = [137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5924 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6033 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 94 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6034 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6041 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [104, 137] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 94 17 74 = [104, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6142 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6149 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 114 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6150 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6225 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 118 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6226 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6227 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 118 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6309 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 122 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6330 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6339 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 122 17 74 = [134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6342 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6457 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [104, 134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 83 126 17 74 = [104, 134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6458 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 17 74 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6553 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [303, 305, 307, 309, 311, 313, 315, 317] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 39597 i j = true →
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

theorem row6554 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [304, 306, 308, 310, 312, 314, 316, 318] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 39597 i j = true →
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

theorem row6557 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 76 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6558 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6561 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [104, 115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 76 21 72 = [104, 115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6562 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [1, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 21 72 = [1, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6575 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [107, 126, 152, 199] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 76 48 72 = [107, 126, 152, 199] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6576 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [4, 23, 49, 96] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 48 72 = [4, 23, 49, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6579 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [107, 110, 122, 126, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 76 5 72 = [107, 110, 122, 126, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6580 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [4, 7, 19, 23, 27] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 5 72 = [4, 7, 19, 23, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6583 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [141, 144, 176, 180, 184] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 76 20 72 = [141, 144, 176, 180, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6584 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [38, 41, 73, 77, 81] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 20 72 = [38, 41, 73, 77, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6639 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6640 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6641 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6642 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6648 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 49 72 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6651 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6652 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6653 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 21 66 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6654 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6655 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 21 72 = [115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6656 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 21 72 = [12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6659 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6660 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6663 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 33 74 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6665 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 78 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6777 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 92 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6778 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6783 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 92 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6784 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6795 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 92 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6796 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6875 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 94 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6876 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6879 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 94 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6880 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6889 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 94 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6890 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6891 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 109 94 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6981 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 108 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6983 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 108 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6984 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6987 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 108 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6988 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6989 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 108 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6990 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6993 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 108 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6994 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7065 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7066 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7067 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7069 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7070 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7071 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7072 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7075 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7076 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7077 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7081 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7082 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7085 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 21 66 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7093 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 110 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7187 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 124 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7188 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7201 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 124 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7202 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7203 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 124 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7247 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [104, 107, 110, 118, 126, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 124 5 72 = [104, 107, 110, 118, 126, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7301 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 77 126 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7302 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7307 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 77 126 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7308 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7309 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [118, 126, 130] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 77 126 5 72 = [118, 126, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7351 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [104, 115, 118, 141, 144, 176, 180, 184] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 77 126 72 20 = [104, 115, 118, 141, 144, 176, 180, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7397 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [319, 321, 323, 325, 327, 329, 331, 333] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row7398 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [320, 322, 324, 326, 328, 330, 332, 334] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 334) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row7399 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 74 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7400 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7401 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 74 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7402 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7411 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 74 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7509 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 78 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7510 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7513 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [163] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 78 49 72 = [163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7514 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 49 72 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7607 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 90 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7608 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7610 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7703 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 94 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7704 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7709 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 94 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7710 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 342 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7805 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 106 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7806 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7810 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7812 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7816 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7817 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 106 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7818 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 344 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7821 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 106 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7935 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 110 17 104 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7936 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 17 104 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7937 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [104, 134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 110 17 74 = [104, 134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7938 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 346 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 17 74 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8019 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 122 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8020 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8029 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 122 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8030 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8036 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 348 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8135 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 75 126 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8136 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8137 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 75 126 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8197 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [335, 337, 339, 341, 343, 345, 347, 349] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row8198 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [336, 338, 340, 342, 344, 346, 348, 350] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 336) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 342) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 342) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 344) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 344) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 346) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 346) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 348) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 348) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row8199 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 70 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8200 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8206 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8284 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8285 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 78 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8286 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8298 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8308 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 33 74 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8411 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 86 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8412 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8418 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8430 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8519 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 94 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8520 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8522 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8612 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8629 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [141, 144, 174, 178, 182] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 102 20 66 = [141, 144, 174, 178, 182] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8630 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [38, 41, 71, 75, 79] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 20 66 = [38, 41, 71, 75, 79] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8675 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 110 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8676 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8696 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8704 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8814 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8815 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 118 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8816 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8898 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8903 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 71 126 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8999 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [351, 353, 355, 357, 359, 361, 363, 365] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)

theorem row9000 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [352, 354, 356, 358, 360, 362, 364, 366] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row9011 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 69 74 5 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9012 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9091 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 77 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9097 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [104, 115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 77 21 72 = [104, 115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9098 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [1, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 21 72 = [1, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9175 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 85 74 21 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9176 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 74 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9183 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 85 104 17 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9187 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 85 104 20 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9191 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 85 74 5 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9321 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 93 66 21 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9322 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 66 21 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9413 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 101 74 5 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9414 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 101 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9519 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 109 17 104 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9521 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 109 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9523 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 109 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9524 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9621 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 117 74 21 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9624 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9629 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [163] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 117 72 49 = [163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9633 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 117 74 5 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9775 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 71 125 66 21 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9776 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 66 21 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9867 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [367, 369, 371, 373, 375, 377, 379, 381] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 2 from ⟨z,hi⟩)

theorem row9868 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [368, 370, 372, 374, 376, 378, 380, 382] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 2 from ⟨z,hi⟩)

theorem row9870 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9872 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 67 60 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 67) (i := 60) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 67 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9942 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9964 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 67 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 67) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 75 33 74 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10044 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 67 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 67) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 83 104 17 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10046 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 67 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 67) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 83 74 17 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10140 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 67 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 67) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 91 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10142 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 67 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 67) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 91 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10242 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 67 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 67) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 99 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10318 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 107 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10324 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 107 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10334 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 67 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 67) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 107 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10456 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 115 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10468 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 67 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 67) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 115 74 33 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10558 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 123 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10570 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 67 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 67) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 123 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10664 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [384, 386, 388, 390, 392, 394, 396, 398] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 67, ∀ j ∉ Joint.decode 67, Census.bit 39597 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 67) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 67).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 67 →
      (univ \ Joint.decode 67).min' (by decide) ∈ J →
      ∃ i ∈ ([60, 52, 44, 36, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 67) (i := 60) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 60 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 67) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 67) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 67) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 67) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 67) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 67) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 67) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 67 4 from ⟨z,hi⟩)

theorem row10665 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 56 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10666 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10671 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [114, 115, 116] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 56 21 40 = [114, 115, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10672 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 21 40 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10673 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 56 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10674 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10675 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [178, 180, 181] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 56 20 40 = [178, 180, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10676 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [75, 77, 78] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 20 40 = [75, 77, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10749 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 58 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10750 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10763 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 58 21 10 = [104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10764 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10765 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [114, 115, 116] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 58 21 40 = [114, 115, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10766 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 21 40 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10767 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 58 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10768 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10867 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 60 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10868 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10869 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 60 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10870 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10871 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 60 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10872 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10891 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 403 → positive (val t A B rest) [114, 116, 178, 179, 181] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 60 40 20 = [114, 116, 178, 179, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10892 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 404 → positive (val t A B rest) [11, 13, 75, 76, 78] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 40 20 = [11, 13, 75, 76, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10965 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 62 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10966 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10969 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 62 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10970 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10985 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [114, 116, 178, 179, 181] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 62 40 20 = [114, 116, 178, 179, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10986 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [11, 13, 75, 76, 78] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 40 20 = [11, 13, 75, 76, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10991 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 405 → positive (val t A B rest) [104, 118, 141, 144, 176, 184] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 121 62 72 20 = [104, 118, 141, 144, 176, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10992 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 406 → positive (val t A B rest) [1, 15, 38, 41, 73, 81] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 72 20 = [1, 15, 38, 41, 73, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11065 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11066 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11067 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11068 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11069 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 17 104 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11071 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11072 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11075 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11076 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11086 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11107 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 407 → positive (val t A B rest) [107, 110, 126, 130] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 120 5 72 = [107, 110, 126, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11108 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 408 → positive (val t A B rest) [4, 7, 23, 27] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 5 72 = [4, 7, 23, 27] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11173 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11174 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11177 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11178 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11180 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11181 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11182 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11189 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 17 104 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11193 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11194 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11197 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11201 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 21 66 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11202 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 410 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11213 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11217 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 409 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 122 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11331 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 124 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11332 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11339 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 124 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11340 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11341 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 124 17 104 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11342 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 17 104 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11378 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [4, 23, 49, 96] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 48 72 = [4, 23, 49, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11395 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 411 → positive (val t A B rest) [114, 115, 116, 178, 180, 181] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 124 40 20 = [114, 115, 116, 178, 180, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11396 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 412 → positive (val t A B rest) [11, 12, 13, 75, 77, 78] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 40 20 = [11, 12, 13, 75, 77, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11439 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 57 126 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11440 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11445 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 57 126 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11446 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11453 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 57 126 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11539 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [399, 401, 403, 405, 407, 409, 411, 413] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 401) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 403) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 403) (rev := false) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 405) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 405) (rev := false) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 407) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 407) (rev := false) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 409) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 409) (rev := false) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 411) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 411) (rev := false) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 413) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)

theorem row11540 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [400, 402, 404, 406, 408, 410, 412, 414] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 400) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 402) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 404) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 404) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 406) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 406) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 408) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 408) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 410) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 410) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 412) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 412) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 414) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row11543 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 52 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11546 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 52) (i := 75) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 52 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11642 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [11, 13, 75, 76, 78] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 54 40 20 = [11, 13, 75, 76, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11645 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [104, 118, 141, 144, 176, 184] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 52) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 54 72 20 = [104, 118, 141, 144, 176, 184] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11705 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 60 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11706 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 52) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 60 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11797 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 117 62 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11798 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 52) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 62 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11921 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 116 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11922 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 52) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 116 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12023 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 118 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12024 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 52) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 118 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12125 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 124 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12134 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [11, 13] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 52) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 124 21 40 = [11, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12222 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12230 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 53 126 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12261 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 52) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 53 126 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12379 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [415, 417, 419, 421, 423, 425, 427, 429] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39597 i j = true →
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

theorem row12380 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [416, 418, 420, 422, 424, 426, 428, 430] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39597 i j = true →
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

theorem row12381 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 50 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12382 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12447 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 54 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12451 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 54 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12452 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12539 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 58 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12540 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12641 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 62 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12642 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12737 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 114 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12738 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12835 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 118 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12836 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 118 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12946 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 49 66 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12953 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 122 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12977 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 122 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13079 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 51 126 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13081 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [161] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 51 126 49 66 = [161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13082 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 49 66 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13163 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [431, 433, 435, 437, 439, 441, 443, 445] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)

theorem row13164 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [432, 434, 436, 438, 440, 442, 444, 446] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)

theorem row13165 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 49 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13166 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13168 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 66 49 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13255 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 53 74 21 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13257 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 53 104 21 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13263 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 53 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13264 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13268 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 66 49 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13275 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 53 104 20 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13283 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 53 66 21 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13407 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 57 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13409 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 57 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13410 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 66 49 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13455 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [104, 114, 117, 137, 165, 169] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 57 66 17 = [104, 114, 117, 137, 165, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13503 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 61 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13504 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 66 49 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13507 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [104, 114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 115 61 66 21 = [104, 114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13613 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 113 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13614 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13699 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 117 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13729 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 117 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13730 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13835 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 121 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13841 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 121 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13842 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13845 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 121 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13846 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13853 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 121 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13854 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13927 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 51 125 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13928 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13929 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 51 125 17 104 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13995 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [447, 449, 451, 453, 455, 457, 459, 461] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 39597 i j = true →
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

theorem row13996 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [448, 450, 452, 454, 456, 458, 460, 462] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 39597 i j = true →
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

theorem row14004 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 44 21 40 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14080 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 21 40 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14082 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 46 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14158 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 60 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14252 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 62 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14358 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14362 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 108 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14452 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14454 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14466 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 110 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14598 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 124 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14712 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 45 126 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14810 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [464, 466, 468, 470, 472, 474, 476, 478] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 39597 i j = true →
      (66 : Nat).testBit i.val ≠ (66 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (66 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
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

theorem row14829 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 42 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14830 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14913 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 46 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14914 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14977 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 58 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14978 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15073 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 62 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15074 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15076 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15077 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 62 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15167 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 106 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15170 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15181 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 106 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15182 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15199 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 106 33 74 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15201 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 106 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15301 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 110 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15302 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15311 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 110 33 74 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15313 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [107, 152] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 110 48 74 = [107, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15397 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 122 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15398 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15407 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 122 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15413 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 122 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15414 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15525 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 43 126 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15526 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15601 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [479, 481, 483, 485, 487, 489, 491, 493] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row15602 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [480, 482, 484, 486, 488, 490, 492, 494] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 39597 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 484) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 486) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 488) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 1 from ⟨z,hi⟩)

theorem row15603 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 41 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15604 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15617 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 41 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15618 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15690 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15695 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 45 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15696 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15783 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 57 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15784 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15789 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 57 10 49 = [135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15794 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 74 33 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15884 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15885 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 61 104 21 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15891 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 61 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15892 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15911 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [114, 117] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 107 61 66 21 = [114, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15922 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 33 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16025 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 105 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16026 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16032 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16035 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 105 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16040 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16113 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 109 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16114 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16116 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 17 104 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16218 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16229 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 121 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16230 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16331 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 43 125 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16332 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16352 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16355 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 43 125 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16356 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16455 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [495, 497, 499, 501, 503, 505, 507, 509] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 39597 i j = true →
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

theorem row16456 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [496, 498, 500, 502, 504, 506, 508, 510] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 39597 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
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

theorem row18021 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 35 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18022 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 35 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18081 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 43 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18082 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 43 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18102 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 43 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18105 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 43 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18106 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 43 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18203 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 51 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18204 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 51 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18213 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 51 74 33 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18283 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 103 103 59 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18284 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 59 66 49 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18383 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 99 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18384 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [31, 58] := by
  intro hv
  have hr : Selector.realizes t B A 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 99 49 66 = [31, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18466 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18473 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 107 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18485 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 107 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18486 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18490 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18503 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 107 33 74 = [141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18609 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 115 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18610 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 115 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18703 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 103 39 123 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18704 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 123 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18710 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 123 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18715 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 103 39 123 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18783 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [543, 545, 547, 549, 551, 553, 555, 557] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 39597 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 35) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 35).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 35 →
      (univ \ Joint.decode 35).min' (by decide) ∈ J →
      ∃ i ∈ ([92, 84, 76, 68, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 543) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 545) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 547) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 555) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 557) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 4 from ⟨z,hi⟩)

theorem row18784 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [544, 546, 548, 550, 552, 554, 556, 558] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 39597 i j = true →
      (84 : Nat).testBit i.val ≠ (84 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 35) :=
    ⟨by decide,fun i => (84 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 35).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 35 →
      (univ \ Joint.decode 35).min' (by decide) ∈ J →
      ∃ i ∈ ([92, 84, 76, 68, 28, 20, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 556) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 558) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 4 from ⟨z,hi⟩)

theorem row18785 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 28) (i := 99) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 28 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18786 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 28) (i := 99) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 28 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18787 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 28) (i := 99) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 28 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18788 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 28) (i := 99) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 28 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18861 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 30 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18862 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 30 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18865 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 30 21 10 = [104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18866 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 30 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18881 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [141, 143, 144, 146, 147] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 125 30 20 10 = [141, 143, 144, 146, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18882 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [38, 40, 41, 43, 44] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 28) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 30 20 10 = [38, 40, 41, 43, 44] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18959 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 60 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18960 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 60 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18965 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [114, 115, 116] := by
  intro hv
  have hr : Selector.realizes t A B 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 60 21 40 = [114, 115, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18968 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [1, 38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 28) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 60 74 20 = [1, 38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19047 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 28) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 62 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19048 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 28) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 62 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19058 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 28) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 62 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19059 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [114, 115, 116] := by
  intro hv
  have hr : Selector.realizes t A B 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 28) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 93 62 21 40 = [114, 115, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19151 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 92 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19152 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 92 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19157 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 92 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19175 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [104, 115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 92 21 72 = [104, 115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19176 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [1, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 92 21 72 = [1, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19202 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [38, 41, 73, 77, 81] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 28) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 92 20 72 = [38, 41, 73, 77, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19253 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 94 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19255 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 61 94 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19256 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 94 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19264 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 94 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19276 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 28) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 94 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19386 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19387 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 124 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19392 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19393 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [114, 116] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 124 21 40 = [114, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19395 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 124 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19396 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19432 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [38, 41, 73, 81] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 28) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 124 20 72 = [38, 41, 73, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19483 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 29 126 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19484 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19486 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19487 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 29 126 21 72 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19494 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19514 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 28) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 29 126 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19581 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [559, 561, 563, 565, 567, 569, 571, 573] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 39597 i j = true →
      (66 : Nat).testBit i.val ≠ (66 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 28) :=
    ⟨by decide,fun i => (66 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 28).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 28 →
      (univ \ Joint.decode 28).min' (by decide) ∈ J →
      ∃ i ∈ ([99, 97, 67, 65, 35, 33, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 559) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 28) (i := 99) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 561) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 28) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 563) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 28) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 565) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 28) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 567) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 28) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 569) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 28) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 571) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 28) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 573) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 28) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 28 1 from ⟨z,hi⟩)

theorem row19582 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [560, 562, 564, 566, 568, 570, 572, 574] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 39597 i j = true →
      (66 : Nat).testBit i.val ≠ (66 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 28) :=
    ⟨by decide,fun i => (66 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 28).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 28 →
      (univ \ Joint.decode 28).min' (by decide) ∈ J →
      ∃ i ∈ ([99, 97, 67, 65, 35, 33, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 560) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 28) (i := 99) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 562) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 28) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 564) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 28) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 566) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 28) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 568) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 28) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 570) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 28) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 572) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 28) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 574) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 28) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 28 1 from ⟨z,hi⟩)

theorem row19589 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 26 21 10 = [104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19590 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 26 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19591 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 26 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19592 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 26 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19663 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [115, 180] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 30 104 20 = [115, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19664 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19667 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 30 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19668 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19669 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 103 123 30 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19751 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 58 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19762 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19765 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 58 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19766 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19853 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [104, 141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 62 74 20 = [104, 141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19855 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [107, 134, 152] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 103 91 62 74 48 = [107, 134, 152] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19856 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19939 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 90 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19940 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 90 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19942 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 90 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19943 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [137] := by
  intro hv
  have hr : Selector.realizes t A B 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 90 17 74 = [137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19959 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 90 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20053 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 94 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20054 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 586 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20059 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 94 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20063 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [104, 137] := by
  intro hv
  have hr : Selector.realizes t A B 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 103 59 94 17 74 = [104, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20159 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 122 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20169 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 122 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20170 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 588 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20187 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 122 17 74 = [134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20188 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 588 → positive (val t A B rest) [31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 17 74 = [31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20189 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [141, 144] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 122 20 74 = [141, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20275 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 27 126 17 104 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20279 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [104, 134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 103 27 126 17 74 = [104, 134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20280 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 590 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 17 74 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20359 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [575, 577, 579, 581, 583, 585, 587, 589] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 39597 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 26) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 26).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 26 →
      (univ \ Joint.decode 26).min' (by decide) ∈ J →
      ∃ i ∈ ([101, 97, 69, 65, 37, 33, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 575) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 577) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 579) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 581) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 583) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 585) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 587) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 589) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 1 from ⟨z,hi⟩)

theorem row20360 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [576, 578, 580, 582, 584, 586, 588, 590] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 39597 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 26) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 26).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 26 →
      (univ \ Joint.decode 26).min' (by decide) ∈ J →
      ∃ i ∈ ([101, 97, 69, 65, 37, 33, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 576) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 578) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 580) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 582) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 584) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 586) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 588) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 590) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 1 from ⟨z,hi⟩)

theorem row21887 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [104, 134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 19 74 17 = [104, 134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21888 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 74 17 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21965 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 625 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 103 119 27 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21966 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 626 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22051 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 627 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 51 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22052 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 628 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22130 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22133 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 103 87 59 66 49 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22249 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [134, 161] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 83 49 66 = [134, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22252 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22337 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 103 55 91 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22350 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22450 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [1, 11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 21 66 = [1, 11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22457 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 115 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22541 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 103 23 123 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22550 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [11, 14] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 21 66 = [11, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22631 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [623, 625, 627, 629, 631, 633, 635, 637] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 623) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 625) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 627) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 629) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 631) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row22632 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [624, 626, 628, 630, 632, 634, 636, 638] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 624) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 626) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 628) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 630) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 632) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row22640 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22712 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [12, 77] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 104 20 = [12, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22808 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22878 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [4, 31, 49] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 74 48 = [4, 31, 49] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22964 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23096 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23098 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23188 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23276 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23370 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [640, 642, 644, 646, 648, 650, 652, 654] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 646) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 648) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 650) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 652) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 654) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row23371 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 13 104 5 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23372 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 104 5 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23377 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 13 74 5 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23378 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 74 5 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23441 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 74 21 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23442 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 74 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23444 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 21 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23445 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [118] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 72 21 = [118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23446 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 72 21 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23447 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 104 5 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23448 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 5 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23451 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 104 20 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23452 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 20 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23455 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 74 5 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23461 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [105, 119] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 96 21 = [105, 119] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23465 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 29 74 17 = [134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23535 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 45 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23536 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 40 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23547 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 45 74 5 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23552 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23629 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 61 74 21 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23630 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 74 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23631 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 61 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23632 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23637 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [163] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 61 72 49 = [163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23641 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 61 74 5 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23645 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 61 72 21 = [115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23646 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 72 21 = [12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23753 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [134, 163] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 77 49 72 = [134, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23754 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [31, 60] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 49 72 = [31, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23757 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [104, 115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 77 21 72 = [104, 115, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23758 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [1, 12, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 21 72 = [1, 12, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23772 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [4, 23, 49, 96] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 48 72 = [4, 23, 49, 96] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23773 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [107, 110, 122, 126, 130] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 77 5 72 = [107, 110, 122, 126, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23843 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 665 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 93 40 84 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23844 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 40 84 = [76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23859 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 665 → positive (val t A B rest) [104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 93 10 21 = [104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23860 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23956 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 104 = [12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23957 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 109 5 104 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23958 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 104 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23959 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [167] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 109 17 104 = [167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23961 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 109 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23962 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23965 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [104, 118] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 109 21 72 = [104, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23966 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [1, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 72 = [1, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24041 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 669 → positive (val t A B rest) [115, 122] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 15 125 5 104 = [115, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24042 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24053 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 669 → positive (val t A B rest) [104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 103 15 125 10 21 = [104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24054 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24058 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 670 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24151 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [655, 657, 659, 661, 663, 665, 667, 669] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 655) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 657) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 659) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 661) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 663) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 665) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 667) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 669) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 669) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row24152 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [656, 658, 660, 662, 664, 666, 668, 670] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 656) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 658) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 660) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 662) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 664) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 666) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 668) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 670) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 670) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row24160 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 672 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24161 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 671 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 103 127 11 49 10 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24162 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 672 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 49 10 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24231 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [115, 167] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 27 104 17 = [115, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24232 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 674 → positive (val t A B rest) [12, 64] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 17 = [12, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24233 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 673 → positive (val t A B rest) [104, 134, 137] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 103 111 27 74 17 = [104, 134, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24234 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 674 → positive (val t A B rest) [1, 31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 74 17 = [1, 31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24317 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 675 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 43 84 40 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24334 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 676 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24337 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 675 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 103 95 43 74 33 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24338 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 676 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 74 33 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24423 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 103 79 59 74 49 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24424 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 74 49 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24428 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [60] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 72 49 = [60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24434 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 74 33 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24520 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24521 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [134] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 75 49 74 = [134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24522 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 49 74 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24531 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 103 63 75 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24540 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [38, 41] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 20 74 = [38, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24542 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 33 74 = [38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24611 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 91 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24612 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24613 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [134, 141, 148] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 103 47 91 33 74 = [134, 141, 148] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24614 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [31, 38, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 33 74 = [31, 38, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24699 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [104] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 107 21 74 = [104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24700 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 74 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24701 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 107 21 104 = [115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24704 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 72 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24709 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [180] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 107 20 104 = [180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24710 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [77] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 20 104 = [77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24713 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 103 31 107 5 74 = [107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24714 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 5 74 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24724 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [31, 34] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 17 74 = [31, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24800 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 104 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24809 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [104, 107, 110] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 103 15 123 5 74 = [104, 107, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24810 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 74 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24815 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [134, 135, 136] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 103 15 123 10 49 = [134, 135, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24816 (agree : Realizes G t 39597) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [31, 32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 10 49 = [31, 32, 33] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row24897 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [671, 673, 675, 677, 679, 681, 683, 685] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 671) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 671) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 673) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 673) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 675) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 675) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 677) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 679) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 681) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 683) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 685) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row24898 (agree : Realizes G t 39597) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [672, 674, 676, 678, 680, 682, 684, 686] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 39597 i j = true →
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
  · refine positive_of_mem (i := 672) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 672) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 674) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 674) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 676) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 676) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 678) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 680) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 682) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 684) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 686) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach39597
