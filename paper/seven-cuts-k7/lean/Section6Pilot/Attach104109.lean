import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic104109
namespace Section6Pilot.Attach104109
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask104109 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[21, 42, 64], [21, 10, 96], [21, 10, 32, 64], [5, 42, 80], [5, 42, 16, 64], [5, 10, 112], [5, 10, 48, 64], [5, 10, 80, 32], [5, 10, 16, 96], [5, 10, 16, 32, 64], [21, 34, 72], [21, 34, 8, 64], [21, 2, 104], [21, 2, 40, 64], [21, 2, 72, 32], [21, 2, 8, 96], [21, 2, 8, 32, 64], [5, 34, 72, 16], [5, 34, 8, 80], [5, 34, 8, 16, 64], [5, 2, 104, 16], [5, 2, 40, 80], [5, 2, 40, 16, 64], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [17, 42, 68], [17, 42, 4, 64], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [1, 42, 84], [1, 42, 20, 64], [1, 10, 84, 32], [1, 10, 20, 96], [1, 10, 20, 32, 64], [1, 42, 68, 16], [1, 42, 4, 80], [1, 42, 4, 16, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [17, 34, 68, 8], [17, 34, 4, 72], [17, 34, 4, 8, 64], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [1, 34, 84, 8], [1, 34, 20, 72], [1, 34, 20, 8, 64], [1, 2, 84, 40], [1, 2, 20, 104], [1, 2, 20, 40, 64], [1, 2, 84, 8, 32], [1, 2, 20, 72, 32], [1, 2, 20, 8, 96], [1, 2, 20, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 173 => some ⟨false,112,15⟩
  | 174 => some ⟨true,112,15⟩
  | 175 => some ⟨false,112,13⟩
  | 176 => some ⟨true,112,13⟩
  | 177 => some ⟨false,112,11⟩
  | 178 => some ⟨true,112,11⟩
  | 179 => some ⟨false,112,9⟩
  | 180 => some ⟨true,112,9⟩
  | 181 => some ⟨false,112,7⟩
  | 182 => some ⟨true,112,7⟩
  | 183 => some ⟨false,112,5⟩
  | 184 => some ⟨true,112,5⟩
  | 185 => some ⟨false,112,3⟩
  | 186 => some ⟨true,112,3⟩
  | 187 => some ⟨false,112,1⟩
  | 188 => some ⟨true,112,1⟩
  | 189 => some ⟨false,104,23⟩
  | 190 => some ⟨true,104,23⟩
  | 191 => some ⟨false,104,21⟩
  | 192 => some ⟨true,104,21⟩
  | 193 => some ⟨false,104,19⟩
  | 194 => some ⟨true,104,19⟩
  | 195 => some ⟨false,104,17⟩
  | 196 => some ⟨true,104,17⟩
  | 197 => some ⟨false,104,7⟩
  | 198 => some ⟨true,104,7⟩
  | 199 => some ⟨false,104,5⟩
  | 200 => some ⟨true,104,5⟩
  | 201 => some ⟨false,104,3⟩
  | 202 => some ⟨true,104,3⟩
  | 203 => some ⟨false,104,1⟩
  | 204 => some ⟨true,104,1⟩
  | 205 => some ⟨false,100,27⟩
  | 206 => some ⟨true,100,27⟩
  | 207 => some ⟨false,100,25⟩
  | 208 => some ⟨true,100,25⟩
  | 209 => some ⟨false,100,19⟩
  | 210 => some ⟨true,100,19⟩
  | 211 => some ⟨false,100,17⟩
  | 212 => some ⟨true,100,17⟩
  | 213 => some ⟨false,100,11⟩
  | 214 => some ⟨true,100,11⟩
  | 215 => some ⟨false,100,9⟩
  | 216 => some ⟨true,100,9⟩
  | 217 => some ⟨false,100,3⟩
  | 218 => some ⟨true,100,3⟩
  | 219 => some ⟨false,100,1⟩
  | 220 => some ⟨true,100,1⟩
  | 221 => some ⟨false,98,29⟩
  | 222 => some ⟨true,98,29⟩
  | 223 => some ⟨false,98,25⟩
  | 224 => some ⟨true,98,25⟩
  | 225 => some ⟨false,98,21⟩
  | 226 => some ⟨true,98,21⟩
  | 227 => some ⟨false,98,17⟩
  | 228 => some ⟨true,98,17⟩
  | 229 => some ⟨false,98,13⟩
  | 230 => some ⟨true,98,13⟩
  | 231 => some ⟨false,98,9⟩
  | 232 => some ⟨true,98,9⟩
  | 233 => some ⟨false,98,5⟩
  | 234 => some ⟨true,98,5⟩
  | 235 => some ⟨false,98,1⟩
  | 236 => some ⟨true,98,1⟩
  | 237 => some ⟨false,97,30⟩
  | 238 => some ⟨true,97,30⟩
  | 239 => some ⟨false,97,26⟩
  | 240 => some ⟨true,97,26⟩
  | 241 => some ⟨false,97,22⟩
  | 242 => some ⟨true,97,22⟩
  | 243 => some ⟨false,97,18⟩
  | 244 => some ⟨true,97,18⟩
  | 245 => some ⟨false,97,14⟩
  | 246 => some ⟨true,97,14⟩
  | 247 => some ⟨false,97,10⟩
  | 248 => some ⟨true,97,10⟩
  | 249 => some ⟨false,97,6⟩
  | 250 => some ⟨true,97,6⟩
  | 251 => some ⟨false,97,2⟩
  | 252 => some ⟨true,97,2⟩
  | 253 => some ⟨false,88,39⟩
  | 254 => some ⟨true,88,39⟩
  | 255 => some ⟨false,88,37⟩
  | 256 => some ⟨true,88,37⟩
  | 257 => some ⟨false,88,35⟩
  | 258 => some ⟨true,88,35⟩
  | 259 => some ⟨false,88,33⟩
  | 260 => some ⟨true,88,33⟩
  | 261 => some ⟨false,88,7⟩
  | 262 => some ⟨true,88,7⟩
  | 263 => some ⟨false,88,5⟩
  | 264 => some ⟨true,88,5⟩
  | 265 => some ⟨false,88,3⟩
  | 266 => some ⟨true,88,3⟩
  | 267 => some ⟨false,88,1⟩
  | 268 => some ⟨true,88,1⟩
  | 269 => some ⟨false,84,43⟩
  | 270 => some ⟨true,84,43⟩
  | 271 => some ⟨false,84,41⟩
  | 272 => some ⟨true,84,41⟩
  | 273 => some ⟨false,84,35⟩
  | 274 => some ⟨true,84,35⟩
  | 275 => some ⟨false,84,33⟩
  | 276 => some ⟨true,84,33⟩
  | 277 => some ⟨false,84,11⟩
  | 278 => some ⟨true,84,11⟩
  | 279 => some ⟨false,84,9⟩
  | 280 => some ⟨true,84,9⟩
  | 281 => some ⟨false,84,3⟩
  | 282 => some ⟨true,84,3⟩
  | 283 => some ⟨false,84,1⟩
  | 284 => some ⟨true,84,1⟩
  | 285 => some ⟨false,82,45⟩
  | 286 => some ⟨true,82,45⟩
  | 287 => some ⟨false,82,41⟩
  | 288 => some ⟨true,82,41⟩
  | 289 => some ⟨false,82,37⟩
  | 290 => some ⟨true,82,37⟩
  | 291 => some ⟨false,82,33⟩
  | 292 => some ⟨true,82,33⟩
  | 293 => some ⟨false,82,13⟩
  | 294 => some ⟨true,82,13⟩
  | 295 => some ⟨false,82,9⟩
  | 296 => some ⟨true,82,9⟩
  | 297 => some ⟨false,82,5⟩
  | 298 => some ⟨true,82,5⟩
  | 299 => some ⟨false,82,1⟩
  | 300 => some ⟨true,82,1⟩
  | 301 => some ⟨false,81,46⟩
  | 302 => some ⟨true,81,46⟩
  | 303 => some ⟨false,81,42⟩
  | 304 => some ⟨true,81,42⟩
  | 305 => some ⟨false,81,38⟩
  | 306 => some ⟨true,81,38⟩
  | 307 => some ⟨false,81,34⟩
  | 308 => some ⟨true,81,34⟩
  | 309 => some ⟨false,81,14⟩
  | 310 => some ⟨true,81,14⟩
  | 311 => some ⟨false,81,10⟩
  | 312 => some ⟨true,81,10⟩
  | 313 => some ⟨false,81,6⟩
  | 314 => some ⟨true,81,6⟩
  | 315 => some ⟨false,81,2⟩
  | 316 => some ⟨true,81,2⟩
  | 317 => some ⟨false,76,51⟩
  | 318 => some ⟨true,76,51⟩
  | 319 => some ⟨false,76,49⟩
  | 320 => some ⟨true,76,49⟩
  | 321 => some ⟨false,76,35⟩
  | 322 => some ⟨true,76,35⟩
  | 323 => some ⟨false,76,33⟩
  | 324 => some ⟨true,76,33⟩
  | 325 => some ⟨false,76,19⟩
  | 326 => some ⟨true,76,19⟩
  | 327 => some ⟨false,76,17⟩
  | 328 => some ⟨true,76,17⟩
  | 329 => some ⟨false,76,3⟩
  | 330 => some ⟨true,76,3⟩
  | 331 => some ⟨false,76,1⟩
  | 332 => some ⟨true,76,1⟩
  | 333 => some ⟨false,74,53⟩
  | 334 => some ⟨true,74,53⟩
  | 335 => some ⟨false,74,49⟩
  | 336 => some ⟨true,74,49⟩
  | 337 => some ⟨false,74,37⟩
  | 338 => some ⟨true,74,37⟩
  | 339 => some ⟨false,74,33⟩
  | 340 => some ⟨true,74,33⟩
  | 341 => some ⟨false,74,21⟩
  | 342 => some ⟨true,74,21⟩
  | 343 => some ⟨false,74,17⟩
  | 344 => some ⟨true,74,17⟩
  | 345 => some ⟨false,74,5⟩
  | 346 => some ⟨true,74,5⟩
  | 347 => some ⟨false,74,1⟩
  | 348 => some ⟨true,74,1⟩
  | 349 => some ⟨false,73,54⟩
  | 350 => some ⟨true,73,54⟩
  | 351 => some ⟨false,73,50⟩
  | 352 => some ⟨true,73,50⟩
  | 353 => some ⟨false,73,38⟩
  | 354 => some ⟨true,73,38⟩
  | 355 => some ⟨false,73,34⟩
  | 356 => some ⟨true,73,34⟩
  | 357 => some ⟨false,73,22⟩
  | 358 => some ⟨true,73,22⟩
  | 359 => some ⟨false,73,18⟩
  | 360 => some ⟨true,73,18⟩
  | 361 => some ⟨false,73,6⟩
  | 362 => some ⟨true,73,6⟩
  | 363 => some ⟨false,73,2⟩
  | 364 => some ⟨true,73,2⟩
  | 365 => some ⟨false,70,57⟩
  | 366 => some ⟨true,70,57⟩
  | 367 => some ⟨false,70,49⟩
  | 368 => some ⟨true,70,49⟩
  | 369 => some ⟨false,70,41⟩
  | 370 => some ⟨true,70,41⟩
  | 371 => some ⟨false,70,33⟩
  | 372 => some ⟨true,70,33⟩
  | 373 => some ⟨false,70,25⟩
  | 374 => some ⟨true,70,25⟩
  | 375 => some ⟨false,70,17⟩
  | 376 => some ⟨true,70,17⟩
  | 377 => some ⟨false,70,9⟩
  | 378 => some ⟨true,70,9⟩
  | 379 => some ⟨false,70,1⟩
  | 380 => some ⟨true,70,1⟩
  | 381 => some ⟨false,69,58⟩
  | 382 => some ⟨true,69,58⟩
  | 383 => some ⟨false,69,50⟩
  | 384 => some ⟨true,69,50⟩
  | 385 => some ⟨false,69,42⟩
  | 386 => some ⟨true,69,42⟩
  | 387 => some ⟨false,69,34⟩
  | 388 => some ⟨true,69,34⟩
  | 389 => some ⟨false,69,26⟩
  | 390 => some ⟨true,69,26⟩
  | 391 => some ⟨false,69,18⟩
  | 392 => some ⟨true,69,18⟩
  | 393 => some ⟨false,69,10⟩
  | 394 => some ⟨true,69,10⟩
  | 395 => some ⟨false,69,2⟩
  | 396 => some ⟨true,69,2⟩
  | 397 => some ⟨false,67,60⟩
  | 398 => some ⟨true,67,60⟩
  | 399 => some ⟨false,67,52⟩
  | 400 => some ⟨true,67,52⟩
  | 401 => some ⟨false,67,44⟩
  | 402 => some ⟨true,67,44⟩
  | 403 => some ⟨false,67,36⟩
  | 404 => some ⟨true,67,36⟩
  | 405 => some ⟨false,67,28⟩
  | 406 => some ⟨true,67,28⟩
  | 407 => some ⟨false,67,20⟩
  | 408 => some ⟨true,67,20⟩
  | 409 => some ⟨false,67,12⟩
  | 410 => some ⟨true,67,12⟩
  | 411 => some ⟨false,67,4⟩
  | 412 => some ⟨true,67,4⟩
  | 413 => some ⟨false,50,77⟩
  | 414 => some ⟨true,50,77⟩
  | 415 => some ⟨false,50,73⟩
  | 416 => some ⟨true,50,73⟩
  | 417 => some ⟨false,50,69⟩
  | 418 => some ⟨true,50,69⟩
  | 419 => some ⟨false,50,65⟩
  | 420 => some ⟨true,50,65⟩
  | 421 => some ⟨false,50,13⟩
  | 422 => some ⟨true,50,13⟩
  | 423 => some ⟨false,50,9⟩
  | 424 => some ⟨true,50,9⟩
  | 425 => some ⟨false,50,5⟩
  | 426 => some ⟨true,50,5⟩
  | 427 => some ⟨false,50,1⟩
  | 428 => some ⟨true,50,1⟩
  | 429 => some ⟨false,49,78⟩
  | 430 => some ⟨true,49,78⟩
  | 431 => some ⟨false,49,74⟩
  | 432 => some ⟨true,49,74⟩
  | 433 => some ⟨false,49,70⟩
  | 434 => some ⟨true,49,70⟩
  | 435 => some ⟨false,49,66⟩
  | 436 => some ⟨true,49,66⟩
  | 437 => some ⟨false,49,14⟩
  | 438 => some ⟨true,49,14⟩
  | 439 => some ⟨false,49,10⟩
  | 440 => some ⟨true,49,10⟩
  | 441 => some ⟨false,49,6⟩
  | 442 => some ⟨true,49,6⟩
  | 443 => some ⟨false,49,2⟩
  | 444 => some ⟨true,49,2⟩
  | 445 => some ⟨false,42,85⟩
  | 446 => some ⟨true,42,85⟩
  | 447 => some ⟨false,42,81⟩
  | 448 => some ⟨true,42,81⟩
  | 449 => some ⟨false,42,69⟩
  | 450 => some ⟨true,42,69⟩
  | 451 => some ⟨false,42,65⟩
  | 452 => some ⟨true,42,65⟩
  | 453 => some ⟨false,42,21⟩
  | 454 => some ⟨true,42,21⟩
  | 455 => some ⟨false,42,17⟩
  | 456 => some ⟨true,42,17⟩
  | 457 => some ⟨false,42,5⟩
  | 458 => some ⟨true,42,5⟩
  | 459 => some ⟨false,42,1⟩
  | 460 => some ⟨true,42,1⟩
  | 461 => some ⟨false,41,86⟩
  | 462 => some ⟨true,41,86⟩
  | 463 => some ⟨false,41,82⟩
  | 464 => some ⟨true,41,82⟩
  | 465 => some ⟨false,41,70⟩
  | 466 => some ⟨true,41,70⟩
  | 467 => some ⟨false,41,66⟩
  | 468 => some ⟨true,41,66⟩
  | 469 => some ⟨false,41,22⟩
  | 470 => some ⟨true,41,22⟩
  | 471 => some ⟨false,41,18⟩
  | 472 => some ⟨true,41,18⟩
  | 473 => some ⟨false,41,6⟩
  | 474 => some ⟨true,41,6⟩
  | 475 => some ⟨false,41,2⟩
  | 476 => some ⟨true,41,2⟩
  | 477 => some ⟨false,38,89⟩
  | 478 => some ⟨true,38,89⟩
  | 479 => some ⟨false,38,81⟩
  | 480 => some ⟨true,38,81⟩
  | 481 => some ⟨false,38,73⟩
  | 482 => some ⟨true,38,73⟩
  | 483 => some ⟨false,38,65⟩
  | 484 => some ⟨true,38,65⟩
  | 485 => some ⟨false,38,25⟩
  | 486 => some ⟨true,38,25⟩
  | 487 => some ⟨false,38,17⟩
  | 488 => some ⟨true,38,17⟩
  | 489 => some ⟨false,38,9⟩
  | 490 => some ⟨true,38,9⟩
  | 491 => some ⟨false,38,1⟩
  | 492 => some ⟨true,38,1⟩
  | 493 => some ⟨false,37,90⟩
  | 494 => some ⟨true,37,90⟩
  | 495 => some ⟨false,37,82⟩
  | 496 => some ⟨true,37,82⟩
  | 497 => some ⟨false,37,74⟩
  | 498 => some ⟨true,37,74⟩
  | 499 => some ⟨false,37,66⟩
  | 500 => some ⟨true,37,66⟩
  | 501 => some ⟨false,37,26⟩
  | 502 => some ⟨true,37,26⟩
  | 503 => some ⟨false,37,18⟩
  | 504 => some ⟨true,37,18⟩
  | 505 => some ⟨false,37,10⟩
  | 506 => some ⟨true,37,10⟩
  | 507 => some ⟨false,37,2⟩
  | 508 => some ⟨true,37,2⟩
  | 509 => some ⟨false,35,92⟩
  | 510 => some ⟨true,35,92⟩
  | 511 => some ⟨false,35,84⟩
  | 512 => some ⟨true,35,84⟩
  | 513 => some ⟨false,35,76⟩
  | 514 => some ⟨true,35,76⟩
  | 515 => some ⟨false,35,68⟩
  | 516 => some ⟨true,35,68⟩
  | 517 => some ⟨false,35,28⟩
  | 518 => some ⟨true,35,28⟩
  | 519 => some ⟨false,35,20⟩
  | 520 => some ⟨true,35,20⟩
  | 521 => some ⟨false,35,12⟩
  | 522 => some ⟨true,35,12⟩
  | 523 => some ⟨false,35,4⟩
  | 524 => some ⟨true,35,4⟩
  | 525 => some ⟨false,26,101⟩
  | 526 => some ⟨true,26,101⟩
  | 527 => some ⟨false,26,97⟩
  | 528 => some ⟨true,26,97⟩
  | 529 => some ⟨false,26,69⟩
  | 530 => some ⟨true,26,69⟩
  | 531 => some ⟨false,26,65⟩
  | 532 => some ⟨true,26,65⟩
  | 533 => some ⟨false,26,37⟩
  | 534 => some ⟨true,26,37⟩
  | 535 => some ⟨false,26,33⟩
  | 536 => some ⟨true,26,33⟩
  | 537 => some ⟨false,26,5⟩
  | 538 => some ⟨true,26,5⟩
  | 539 => some ⟨false,26,1⟩
  | 540 => some ⟨true,26,1⟩
  | 541 => some ⟨false,25,102⟩
  | 542 => some ⟨true,25,102⟩
  | 543 => some ⟨false,25,98⟩
  | 544 => some ⟨true,25,98⟩
  | 545 => some ⟨false,25,70⟩
  | 546 => some ⟨true,25,70⟩
  | 547 => some ⟨false,25,66⟩
  | 548 => some ⟨true,25,66⟩
  | 549 => some ⟨false,25,38⟩
  | 550 => some ⟨true,25,38⟩
  | 551 => some ⟨false,25,34⟩
  | 552 => some ⟨true,25,34⟩
  | 553 => some ⟨false,25,6⟩
  | 554 => some ⟨true,25,6⟩
  | 555 => some ⟨false,25,2⟩
  | 556 => some ⟨true,25,2⟩
  | 557 => some ⟨false,22,105⟩
  | 558 => some ⟨true,22,105⟩
  | 559 => some ⟨false,22,97⟩
  | 560 => some ⟨true,22,97⟩
  | 561 => some ⟨false,22,73⟩
  | 562 => some ⟨true,22,73⟩
  | 563 => some ⟨false,22,65⟩
  | 564 => some ⟨true,22,65⟩
  | 565 => some ⟨false,22,41⟩
  | 566 => some ⟨true,22,41⟩
  | 567 => some ⟨false,22,33⟩
  | 568 => some ⟨true,22,33⟩
  | 569 => some ⟨false,22,9⟩
  | 570 => some ⟨true,22,9⟩
  | 571 => some ⟨false,22,1⟩
  | 572 => some ⟨true,22,1⟩
  | 573 => some ⟨false,21,106⟩
  | 574 => some ⟨true,21,106⟩
  | 575 => some ⟨false,21,98⟩
  | 576 => some ⟨true,21,98⟩
  | 577 => some ⟨false,21,74⟩
  | 578 => some ⟨true,21,74⟩
  | 579 => some ⟨false,21,66⟩
  | 580 => some ⟨true,21,66⟩
  | 581 => some ⟨false,21,42⟩
  | 582 => some ⟨true,21,42⟩
  | 583 => some ⟨false,21,34⟩
  | 584 => some ⟨true,21,34⟩
  | 585 => some ⟨false,21,10⟩
  | 586 => some ⟨true,21,10⟩
  | 587 => some ⟨false,21,2⟩
  | 588 => some ⟨true,21,2⟩
  | 589 => some ⟨false,19,108⟩
  | 590 => some ⟨true,19,108⟩
  | 591 => some ⟨false,19,100⟩
  | 592 => some ⟨true,19,100⟩
  | 593 => some ⟨false,19,76⟩
  | 594 => some ⟨true,19,76⟩
  | 595 => some ⟨false,19,68⟩
  | 596 => some ⟨true,19,68⟩
  | 597 => some ⟨false,19,44⟩
  | 598 => some ⟨true,19,44⟩
  | 599 => some ⟨false,19,36⟩
  | 600 => some ⟨true,19,36⟩
  | 601 => some ⟨false,19,12⟩
  | 602 => some ⟨true,19,12⟩
  | 603 => some ⟨false,19,4⟩
  | 604 => some ⟨true,19,4⟩
  | 605 => some ⟨false,14,113⟩
  | 606 => some ⟨true,14,113⟩
  | 607 => some ⟨false,14,97⟩
  | 608 => some ⟨true,14,97⟩
  | 609 => some ⟨false,14,81⟩
  | 610 => some ⟨true,14,81⟩
  | 611 => some ⟨false,14,65⟩
  | 612 => some ⟨true,14,65⟩
  | 613 => some ⟨false,14,49⟩
  | 614 => some ⟨true,14,49⟩
  | 615 => some ⟨false,14,33⟩
  | 616 => some ⟨true,14,33⟩
  | 617 => some ⟨false,14,17⟩
  | 618 => some ⟨true,14,17⟩
  | 619 => some ⟨false,14,1⟩
  | 620 => some ⟨true,14,1⟩
  | 621 => some ⟨false,13,114⟩
  | 622 => some ⟨true,13,114⟩
  | 623 => some ⟨false,13,98⟩
  | 624 => some ⟨true,13,98⟩
  | 625 => some ⟨false,13,82⟩
  | 626 => some ⟨true,13,82⟩
  | 627 => some ⟨false,13,66⟩
  | 628 => some ⟨true,13,66⟩
  | 629 => some ⟨false,13,50⟩
  | 630 => some ⟨true,13,50⟩
  | 631 => some ⟨false,13,34⟩
  | 632 => some ⟨true,13,34⟩
  | 633 => some ⟨false,13,18⟩
  | 634 => some ⟨true,13,18⟩
  | 635 => some ⟨false,13,2⟩
  | 636 => some ⟨true,13,2⟩
  | 637 => some ⟨false,11,116⟩
  | 638 => some ⟨true,11,116⟩
  | 639 => some ⟨false,11,100⟩
  | 640 => some ⟨true,11,100⟩
  | 641 => some ⟨false,11,84⟩
  | 642 => some ⟨true,11,84⟩
  | 643 => some ⟨false,11,68⟩
  | 644 => some ⟨true,11,68⟩
  | 645 => some ⟨false,11,52⟩
  | 646 => some ⟨true,11,52⟩
  | 647 => some ⟨false,11,36⟩
  | 648 => some ⟨true,11,36⟩
  | 649 => some ⟨false,11,20⟩
  | 650 => some ⟨true,11,20⟩
  | 651 => some ⟨false,11,4⟩
  | 652 => some ⟨true,11,4⟩
  | 653 => some ⟨false,7,120⟩
  | 654 => some ⟨true,7,120⟩
  | 655 => some ⟨false,7,104⟩
  | 656 => some ⟨true,7,104⟩
  | 657 => some ⟨false,7,88⟩
  | 658 => some ⟨true,7,88⟩
  | 659 => some ⟨false,7,72⟩
  | 660 => some ⟨true,7,72⟩
  | 661 => some ⟨false,7,56⟩
  | 662 => some ⟨true,7,56⟩
  | 663 => some ⟨false,7,40⟩
  | 664 => some ⟨true,7,40⟩
  | 665 => some ⟨false,7,24⟩
  | 666 => some ⟨true,7,24⟩
  | 667 => some ⟨false,7,8⟩
  | 668 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 86, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row414 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 112 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row415 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row420 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 112 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row421 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 42 80 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row431 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [19, 61, 73] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 34 80 = [19, 61, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row476 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 114 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row477 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row484 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 114 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row486 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 114 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row487 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row509 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [4, 19, 42, 73] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 80 34 = [4, 19, 42, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row562 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row563 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row566 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 34 84 = [147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row568 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row569 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row574 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [90, 128] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 42 80 = [90, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row575 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [4, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 42 80 = [4, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row580 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row612 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [88, 102, 125, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 116 96 20 = [88, 102, 125, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row656 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 118 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row657 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 40 84 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row658 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 118 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row659 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row672 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [88, 102, 125, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 118 96 20 = [88, 102, 125, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row673 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [2, 16, 39, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 96 20 = [2, 16, 39, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row676 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [90, 108, 128, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 118 40 80 = [90, 108, 128, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row677 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [4, 22, 42, 77] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 40 80 = [4, 22, 42, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row740 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 120 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row741 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row744 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 120 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row745 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row746 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [151] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 120 20 104 = [151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row751 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row752 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 120 21 96 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row753 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row763 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row836 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row837 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row843 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row848 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row849 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row850 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 84 34 = [147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row852 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row854 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [151] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 20 104 = [151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row866 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 122 21 96 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row867 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row881 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [4, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 80 42 = [4, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row994 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 124 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row995 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row996 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 124 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row997 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1008 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [88, 102, 120, 145] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 124 17 96 = [88, 102, 120, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1013 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [4, 19, 42, 73] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 34 80 = [4, 19, 42, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1030 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [88, 99, 102, 125, 151, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 124 96 20 = [88, 99, 102, 125, 151, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1031 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [2, 13, 16, 39, 65, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 96 20 = [2, 13, 16, 39, 65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1076 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 113 126 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1077 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1085 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1086 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 113 126 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1087 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1106 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [88, 102, 120, 145] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 113 126 17 96 = [88, 102, 120, 145] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1107 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [2, 16, 34, 59] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 17 96 = [2, 16, 34, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1126 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [88, 99, 102, 125, 151, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 113 126 96 20 = [88, 99, 102, 125, 151, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1162 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [173, 175, 177, 179, 181, 183, 185, 187] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 173) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 175) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 177) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 179) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 181) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 183) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1163 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [174, 176, 178, 180, 182, 184, 186, 188] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 174) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 176) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 178) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 180) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 182) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 184) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1164 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 104 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1165 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1166 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 104 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1167 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1168 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 104 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1169 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1244 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 106 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1245 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1248 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 106 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1249 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1256 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 106 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1257 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1260 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 106 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1388 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 108 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1389 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1394 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 108 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1422 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [90, 108, 122, 128, 150, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 108 80 40 = [90, 108, 122, 128, 150, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1462 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 110 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1463 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1472 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 110 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1512 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [117, 122, 127, 140, 150, 161] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 110 40 68 = [117, 122, 127, 140, 150, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1552 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 120 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1553 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1568 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 120 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1602 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [117, 122, 127, 140, 150, 161] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 120 68 40 = [117, 122, 127, 140, 150, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1642 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 122 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1643 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1658 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 122 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1690 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [90, 108, 122, 128, 150, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 122 40 80 = [90, 108, 122, 128, 150, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1740 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 124 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1741 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1746 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 124 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1758 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 124 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1759 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1820 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 105 126 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1822 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 105 126 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1823 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1836 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [117, 127, 140, 161] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 105 126 40 68 = [117, 127, 140, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1839 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [4, 22, 42, 77] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 40 80 = [4, 22, 42, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1878 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [189, 191, 193, 195, 197, 199, 201, 203] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 195) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 197) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 199) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row1879 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [190, 192, 194, 196, 198, 200, 202, 204] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row1882 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 100 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1883 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1884 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 100 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1885 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 42 68 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1948 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 102 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1949 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1953 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1954 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 102 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1955 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1968 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [117, 127, 137, 157] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 102 68 34 = [117, 127, 137, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1969 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [31, 41, 51, 71] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 68 34 = [31, 41, 51, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2034 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 108 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2035 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2037 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2045 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2046 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 108 21 96 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2047 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2052 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 108 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2053 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2122 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 110 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2123 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2127 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2129 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2137 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 84 34 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2145 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2152 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 110 21 96 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2153 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2160 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [117, 127] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 110 68 42 = [117, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2274 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 116 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2275 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2279 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2280 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 116 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2281 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2286 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [117, 127] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 116 42 68 = [117, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2376 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 118 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2377 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 40 84 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2378 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 118 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2379 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2399 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [2, 16, 39, 69] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 96 20 = [2, 16, 39, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2400 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [117, 127, 140, 161] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 118 40 68 = [117, 127, 140, 161] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2401 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [31, 41, 54, 75] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 40 68 = [31, 41, 54, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2458 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 124 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2459 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2462 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 124 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2463 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2478 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [117, 127, 137, 157] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 124 34 68 = [117, 127, 137, 157] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2479 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [31, 41, 51, 71] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 34 68 = [31, 41, 51, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2490 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [87, 90, 91, 100, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 124 5 40 = [87, 90, 91, 100, 108, 109] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [1, 11, 12, 37, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 34 20 = [1, 11, 12, 37, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2548 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 101 126 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2549 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2556 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 101 126 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2562 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 101 126 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2563 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 68 42 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2640 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [205, 207, 209, 211, 213, 215, 217, 219] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)

theorem row2641 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [206, 208, 210, 212, 214, 216, 218, 220] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)

theorem row2642 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 98 29 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 98) (i := 29) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 98 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2722 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 98 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 98) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 102 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2838 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [90, 128] := by
  intro hv
  have hr : Selector.realizes t A B 98 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 98) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 106 80 42 = [90, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2956 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 98 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 98) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 110 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3050 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 98 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 98) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 114 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3128 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [90, 128] := by
  intro hv
  have hr : Selector.realizes t A B 98 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 98) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 118 42 80 = [90, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3212 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 98 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 98) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 122 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3292 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 98 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 98) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 99 126 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3352 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [221, 223, 225, 227, 229, 231, 233, 235] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 98, ∀ j ∉ Joint.decode 98, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 98) (i := 29) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 29 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 98) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 98) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 98) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 98) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 98) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 98) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 98) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 98 1 from ⟨z,hi⟩)

theorem row3354 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 97 30 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 97) (i := 30) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 97 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3355 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 97 30 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 97) (i := 30) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 97 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3410 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 101 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3411 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 101 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3418 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 97 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 97) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 101 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3500 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 105 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3502 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 105 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3513 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 97 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 97) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 105 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3574 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 109 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3575 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 109 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3591 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [2, 16, 34, 59] := by
  intro hv
  have hr : Selector.realizes t B A 97 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 97) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 109 17 96 = [2, 16, 34, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3660 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 113 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3661 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 113 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3697 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [2, 16, 34, 59] := by
  intro hv
  have hr : Selector.realizes t B A 97 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 97) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 113 96 17 = [2, 16, 34, 59] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3748 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 117 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3754 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 117 104 5 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3757 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 97 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 97) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 117 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3890 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 121 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3891 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 97 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 97) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 121 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3980 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 99 125 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3983 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 97 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 97) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 99 125 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4050 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [237, 239, 241, 243, 245, 247, 249, 251] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 97, ∀ j ∉ Joint.decode 97, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 97) (i := 30) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 30 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 97) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 97) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 97) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 97) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 97) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 97) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 97) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 97 2 from ⟨z,hi⟩)

theorem row4051 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [238, 240, 242, 244, 246, 248, 250, 252] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 97, ∀ j ∉ Joint.decode 97, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 238) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 97) (i := 30) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 30 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 97) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 97) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 97) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 97) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 97) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 97) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 97) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 97 2 from ⟨z,hi⟩)

theorem row4054 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 88 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4055 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4056 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 88 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4057 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 88 42 80 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4120 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 90 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4121 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4128 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 90 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4129 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4130 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 90 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4131 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 90 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4212 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 92 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4213 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4214 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 92 10 84 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4215 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4218 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 92 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4219 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 92 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4300 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 94 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4301 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 40 84 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4303 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4320 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [97, 101, 148, 154] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 94 72 20 = [97, 101, 148, 154] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4321 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [11, 15, 62, 68] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 94 72 20 = [11, 15, 62, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4326 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 259 → positive (val t A B rest) [90, 108, 128, 163] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 121 94 40 80 = [90, 108, 128, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4382 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 120 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4383 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4386 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 120 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4387 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4393 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4407 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 120 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4483 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4484 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4485 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4486 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [100] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 21 40 = [100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4491 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4494 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 84 10 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4495 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 84 10 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4496 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4497 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4500 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4506 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 122 21 10 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4513 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 122 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4636 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 124 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4637 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4640 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 124 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4641 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4656 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [97, 101, 138, 144] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 124 17 72 = [97, 101, 138, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4657 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [11, 15, 52, 58] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 17 72 = [11, 15, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4668 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [87, 88, 89, 123, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 124 10 20 = [87, 88, 89, 123, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4669 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [1, 2, 3, 37, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 124 10 20 = [1, 2, 3, 37, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4672 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [97, 99, 101, 148, 151, 154] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 124 72 20 = [97, 99, 101, 148, 151, 154] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4726 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 89 126 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4727 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4730 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 89 126 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4731 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4732 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 89 126 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4733 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4744 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [97, 101, 138, 144] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 89 126 17 72 = [97, 101, 138, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4745 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [11, 15, 52, 58] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 89 126 17 72 = [11, 15, 52, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4812 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [253, 255, 257, 259, 261, 263, 265, 267] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 259) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 259) (rev := false) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)

theorem row4813 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [254, 256, 258, 260, 262, 264, 266, 268] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 88 1 from ⟨z,hi⟩)

theorem row4814 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 84 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4815 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4817 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4818 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 84 34 84 = [147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4819 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4820 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 84 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4821 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 43) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 84 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4892 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 86 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4893 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 40 84 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4895 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4905 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [11, 15, 62, 68] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 86 72 20 = [11, 15, 62, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4906 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [88, 102, 125, 155] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 84) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 86 96 20 = [88, 102, 125, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4950 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 92 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4951 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4956 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 92 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4957 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4983 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [1, 11, 12, 37, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 92 34 20 = [1, 11, 12, 37, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5022 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 94 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5023 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5033 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5034 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 117 94 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5035 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5043 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [61, 64, 67] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 94 84 8 = [61, 64, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5122 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 116 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5123 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5134 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 116 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5135 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5145 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [61, 64, 67] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 116 8 84 = [61, 64, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5212 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 118 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5213 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5220 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 118 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5221 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5222 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 118 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5223 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 118 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5302 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 124 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5303 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5305 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5307 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5313 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5315 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5324 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 124 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5325 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 124 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5382 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 85 126 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5383 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5385 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5398 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 85 126 84 34 = [147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5399 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 84 34 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5400 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 85 126 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5401 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 84 40 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5407 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5415 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 85 126 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5528 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [269, 271, 273, 275, 277, 279, 281, 283] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 104109 i j = true →
      (42 : Nat).testBit i.val ≠ (42 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (42 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)

theorem row5529 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [270, 272, 274, 276, 278, 280, 282, 284] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 104109 i j = true →
      (42 : Nat).testBit i.val ≠ (42 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (42 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 84) (i := 43) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 84) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 84) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)

theorem row5531 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 42 80 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5599 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [4, 42] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 42 80 = [4, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5659 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5751 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5837 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5925 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6059 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [4, 42] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 80 42 = [4, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6159 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6227 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [286, 288, 290, 292, 294, 296, 298, 300] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 286) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 288) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 290) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 294) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 1 from ⟨z,hi⟩)

theorem row6228 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 81 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6229 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 81) (i := 46) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 81 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6320 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 85 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6338 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 85 96 21 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6339 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 81) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 85 96 21 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6456 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 89 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6457 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 81) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 89 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6540 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 93 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6543 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 81) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 93 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6634 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 113 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6635 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 81) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 113 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6710 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 117 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6712 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 117 72 21 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6713 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 81) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 117 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6800 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 121 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6801 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 121 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6808 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [88, 102] := by
  intro hv
  have hr : Selector.realizes t A B 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 81) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 121 21 96 = [88, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6878 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 83 125 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6879 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 81) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 125 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6938 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [301, 303, 305, 307, 309, 311, 313, 315] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 104109 i j = true →
      (42 : Nat).testBit i.val ≠ (42 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (42 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 81 2 from ⟨z,hi⟩)

theorem row6939 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [302, 304, 306, 308, 310, 312, 314, 316] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 104109 i j = true →
      (42 : Nat).testBit i.val ≠ (42 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (42 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 81) (i := 46) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 81) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 81) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 81) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 81) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 81) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 81) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 81) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 81 2 from ⟨z,hi⟩)

theorem row6944 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 76 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6945 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 76 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6946 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 51) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 76 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7004 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 78 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7016 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 86 125 78 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7017 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 78 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7101 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7102 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 92 10 84 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7105 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7106 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 92 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7107 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 92 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7182 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 94 40 84 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7183 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 40 84 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7184 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 109 94 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7185 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 94 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7262 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 108 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7265 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7272 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [97, 101] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 108 21 72 = [97, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7273 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 108 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7351 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7356 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 110 84 10 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7361 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 84 34 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7362 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 110 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7374 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [97, 101] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 93 110 21 72 = [97, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7375 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 93 110 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7484 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 124 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7485 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 124 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7488 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 124 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7594 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 77 126 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7595 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 77 126 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7604 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 77 126 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7610 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 77 126 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7690 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [317, 319, 321, 323, 325, 327, 329, 331] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)

theorem row7691 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [318, 320, 322, 324, 326, 328, 330, 332] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 51) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 76) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)

theorem row7692 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 74 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7780 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 78 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7850 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 90 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7928 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 94 10 84 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8010 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 106 84 10 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8138 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 110 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8242 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 122 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8326 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 75 126 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8390 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [333, 335, 337, 339, 341, 343, 345, 347] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row8394 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 73 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8395 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8446 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 77 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8447 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8540 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 89 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8541 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8627 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8634 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 93 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8650 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [97, 101] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 93 72 21 = [97, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8651 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 72 21 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8756 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 105 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8757 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8762 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [97, 101] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 105 21 72 = [97, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8818 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 109 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8819 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 360 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8896 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 121 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8897 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 362 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9006 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 75 125 72 21 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9007 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9072 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [349, 351, 353, 355, 357, 359, 361, 363] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 2 from ⟨z,hi⟩)

theorem row9073 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [350, 352, 354, 356, 358, 360, 362, 364] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 104109 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 73) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 73).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 73 →
      (univ \ Joint.decode 73).min' (by decide) ∈ J →
      ∃ i ∈ ([54, 50, 38, 34, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)

theorem row9756 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 69 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9757 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 69 58 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 69 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9844 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 77 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9845 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 69 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 69) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 77 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9914 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 85 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9920 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 85 104 5 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9931 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9945 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 72 21 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9947 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 69 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 85 96 21 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10052 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 93 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10054 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 93 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10057 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 69 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 93 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10138 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 101 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10139 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 69 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 69) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 101 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10214 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 109 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10216 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 109 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10227 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 69 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 109 21 96 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10302 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 117 72 21 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10303 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 69 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 117 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10390 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 71 125 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10391 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 69 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 125 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10454 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [381, 383, 385, 387, 389, 391, 393, 395] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 69 2 from ⟨z,hi⟩)

theorem row10455 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [382, 384, 386, 388, 390, 392, 394, 396] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 69, ∀ j ∉ Joint.decode 69, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 69) (i := 58) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 58 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 69) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 69) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 69) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 69) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 69) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 69) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 69) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 69 2 from ⟨z,hi⟩)

theorem row11066 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 50 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11072 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 413 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 50 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11073 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 414 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11140 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 54 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11141 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 416 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11144 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 415 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 54 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11226 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 58 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11230 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [123] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 58 20 42 = [123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11236 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 417 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 58 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11237 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 418 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 84 40 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11338 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 62 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11340 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 419 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 62 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11341 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 420 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11414 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 114 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11415 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11432 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [105, 147, 159] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 114 34 80 = [105, 147, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11480 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 118 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11486 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 118 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11487 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 118 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11488 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [87, 123] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 118 42 20 = [87, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11564 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 122 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11566 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 122 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11567 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11684 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 51 126 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11690 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 51 126 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11727 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [1, 11, 12, 37, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 34 20 = [1, 11, 12, 37, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11772 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [413, 415, 417, 419, 421, 423, 425, 427] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 413) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 413) (rev := false) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 415) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 415) (rev := false) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 417) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 417) (rev := false) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 419) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 419) (rev := false) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 421) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 423) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 425) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 427) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)

theorem row11773 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [414, 416, 418, 420, 422, 424, 426, 428] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 414) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 414) (rev := true) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 416) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 416) (rev := true) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 418) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 418) (rev := true) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 420) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 420) (rev := true) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 422) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 424) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 426) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 428) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)

theorem row11774 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 49 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11775 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11780 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 49 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11781 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11849 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11850 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 53 104 21 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11852 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [100] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 53 40 21 = [100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11855 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11877 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11879 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 42 20 = [36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11956 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 57 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11957 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11960 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [87, 99, 100] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 57 21 40 = [87, 99, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11961 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12046 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 61 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12047 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 34 21 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12048 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 115 61 96 21 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12049 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12122 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 113 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12128 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 113 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12129 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12188 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 117 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12189 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12195 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12198 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 117 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12209 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12306 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 121 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12307 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12309 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12311 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12314 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [87, 100] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 121 21 40 = [87, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12317 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12391 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12392 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 51 125 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12393 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12398 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 51 125 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12399 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 34 21 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12480 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [429, 431, 433, 435, 437, 439, 441, 443] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 429) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row12481 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [430, 432, 434, 436, 438, 440, 442, 444] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 104109 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 430) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row12482 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 42 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12483 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12489 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 84 10 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12492 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 42 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 84 40 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12497 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 5 42 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12502 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 42 17 42 = [117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12503 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 17 42 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12584 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 46 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12585 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12586 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 46 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12587 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12642 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 58 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12643 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12645 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 68 42 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12647 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [51, 61, 71] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 68 34 = [51, 61, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12716 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 62 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12717 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12720 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 62 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12721 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [1, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 42 20 = [1, 36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12788 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 106 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12789 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12790 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 106 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12791 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12795 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12803 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 5 42 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12812 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 106 17 42 = [117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12813 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 17 42 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12900 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 110 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12901 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12906 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 110 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12907 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 110 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12908 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 110 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12990 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 122 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12991 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13000 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 122 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13001 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 122 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13080 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 126 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13081 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13083 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13086 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 126 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13087 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13088 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [87, 123] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 126 42 20 = [87, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13091 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [31, 41] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 42 68 = [31, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13146 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [445, 447, 449, 451, 453, 455, 457, 459] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row13147 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [446, 448, 450, 452, 454, 456, 458, 460] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 1 from ⟨z,hi⟩)

theorem row13148 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 41 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13149 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13150 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [87, 99, 100] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 41 21 40 = [87, 99, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13151 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13212 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 45 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13213 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13218 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 45 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13253 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [1, 13, 14, 31, 32, 54, 55, 56] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 17 40 = [1, 13, 14, 31, 32, 54, 55, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13288 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 57 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13289 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13294 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 57 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13295 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13371 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13372 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 61 104 21 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13376 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 61 104 5 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13377 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13378 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 61 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13394 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 107 61 42 17 = [117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13395 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13470 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 105 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13472 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 105 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13473 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13474 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 105 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13479 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [1, 14] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 21 40 = [1, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13534 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 109 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13535 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13540 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 109 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13543 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 42 68 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13620 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 121 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13621 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13632 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 121 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13633 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13708 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 125 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13709 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13710 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 125 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13728 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 43 125 42 17 = [117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13729 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13806 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [461, 463, 465, 467, 469, 471, 473, 475] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row13807 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [462, 464, 466, 468, 470, 472, 474, 476] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)

theorem row13808 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 38 84 34 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13809 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13810 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 38 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13811 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 38 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13872 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 46 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13873 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13875 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13876 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [123] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 46 20 42 = [123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13877 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 20 42 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13879 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 46 84 10 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13882 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 46 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13964 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 54 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13965 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13970 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 54 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13971 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [1, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 54 42 20 = [1, 36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13988 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [97, 98, 147, 148, 149] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 54 34 20 = [97, 98, 147, 148, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14054 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 62 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14055 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 62 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14056 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 62 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14132 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 102 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14133 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14135 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 102 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14136 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 102 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14200 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 110 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14201 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14202 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 110 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14203 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14209 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 110 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14226 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 110 20 42 = [122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14314 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 118 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14315 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14317 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14320 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 118 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14325 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [1, 37] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 118 42 20 = [1, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14396 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 126 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14397 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14400 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 126 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14401 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14404 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 126 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14405 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 126 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14484 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [477, 479, 481, 483, 485, 487, 489, 491] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)

theorem row14485 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [478, 480, 482, 484, 486, 488, 490, 492] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 484) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 486) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 488) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 38 1 from ⟨z,hi⟩)

theorem row14486 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 37 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14487 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 37 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14492 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 37 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 37 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14503 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [11, 12, 18, 19, 20] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 37 34 5 = [11, 12, 18, 19, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14554 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 45 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14555 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 45 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14558 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [87, 99, 100] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 45 21 40 = [87, 99, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14559 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 45 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14629 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14630 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 53 104 21 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14631 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 104 21 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14632 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [100] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 53 40 21 = [100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14633 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [14] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 40 21 = [14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14643 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 42 5 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14738 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 61 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14739 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 61 34 21 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14741 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 61 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14814 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 101 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14815 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14816 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 101 21 96 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14817 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14819 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 101 42 68 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14890 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 109 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14891 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 109 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14893 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 109 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14898 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [87, 100] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 109 21 40 = [87, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14899 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [1, 14] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 109 21 40 = [1, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14970 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 117 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14971 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14973 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14977 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14980 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 117 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14981 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14985 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 117 42 5 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15080 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 125 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15081 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 125 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15085 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 125 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15088 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 125 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15089 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 125 34 21 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15168 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [493, 495, 497, 499, 501, 503, 505, 507] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 507) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 2 from ⟨z,hi⟩)

theorem row15169 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [494, 496, 498, 500, 502, 504, 506, 508] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 104109 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 506) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 508) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 37 2 from ⟨z,hi⟩)

theorem row15172 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 35 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15173 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 35 92 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 35) (i := 92) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 35 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15234 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 43 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15237 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 35 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 35) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 43 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15326 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 51 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15327 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 51 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15333 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 35 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 35) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 51 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15416 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 86 103 59 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15417 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 35 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 35) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 59 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15492 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 99 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 35 28 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 35) (i := 28) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 99 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15546 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 107 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15549 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 35 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 35) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 107 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15660 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 115 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15661 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 115 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15662 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 115 42 80 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15663 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 35 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 35) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 115 42 80 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15730 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 39 123 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15731 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 35 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 35) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 39 123 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15806 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [509, 511, 513, 515, 517, 519, 521, 523] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 515) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 35 4 from ⟨z,hi⟩)

theorem row15807 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [510, 512, 514, 516, 518, 520, 522, 524] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 35, ∀ j ∉ Joint.decode 35, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 35) (i := 92) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 92 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 35) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 35) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 35) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 35) (i := 28) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 28 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 35) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 35) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 35) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 35 4 from ⟨z,hi⟩)

theorem row15809 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 26 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15814 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 26 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15815 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 26 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15876 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 30 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15877 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15880 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 30 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15881 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [1, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 42 20 = [1, 36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15893 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [2, 3, 38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 10 20 = [2, 3, 38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15911 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [1, 2, 3, 31, 32, 33, 34, 35] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 30 17 10 = [1, 2, 3, 31, 32, 33, 34, 35] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15950 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15951 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15956 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 84 10 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15957 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 84 10 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15960 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15962 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 21 10 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15963 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15966 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 21 34 = [97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15973 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 58 20 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15976 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [90, 128] := by
  intro hv
  have hr : Selector.realizes t A B 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 58 80 42 = [90, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16060 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 62 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16061 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16062 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [90, 122, 128] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 62 80 42 = [90, 122, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16063 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 80 42 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16100 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [87, 88, 89, 122, 123, 124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 62 10 20 = [87, 88, 89, 122, 123, 124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16101 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [1, 2, 3, 36, 37, 38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 62 10 20 = [1, 2, 3, 36, 37, 38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16136 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 90 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16137 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 534 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 90 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16213 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16215 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16218 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 94 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16219 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16221 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [1, 37] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 42 20 = [1, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16241 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [2, 3, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 94 10 20 = [2, 3, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16293 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16294 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 122 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16295 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16304 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 122 21 10 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16305 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 26) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 122 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16402 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 126 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16403 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16406 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 126 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16410 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 126 17 42 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16411 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 17 42 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16440 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [87, 88, 89, 123, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 126 10 20 = [87, 88, 89, 123, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16441 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [1, 2, 3, 37, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 126 10 20 = [1, 2, 3, 37, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16490 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [525, 527, 529, 531, 533, 535, 537, 539] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 527) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 529) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 531) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 533) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 535) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 537) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 539) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 26 1 from ⟨z,hi⟩)

theorem row16491 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [526, 528, 530, 532, 534, 536, 538, 540] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 526) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 26) (i := 101) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 528) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 26) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 530) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 26) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 532) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 26) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 534) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 26) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 536) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 26) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 538) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 26) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 540) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 26) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 26 1 from ⟨z,hi⟩)

theorem row16492 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 25 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 25 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16494 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 25 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16495 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 25 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16500 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [97, 101, 138, 144] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 25 72 17 = [97, 101, 138, 144] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16557 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16558 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 29 104 21 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16559 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 104 21 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16564 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 29 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16565 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 104 17 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16568 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 123 29 10 21 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16569 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 10 21 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16575 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 72 21 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16585 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16648 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 57 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16649 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16654 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [87, 99, 100] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 57 21 40 = [87, 99, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16655 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16661 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [31, 41, 54, 75] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 68 40 = [31, 41, 54, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16738 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 91 61 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16739 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 61 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16741 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 61 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16816 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 89 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16817 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 89 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16818 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 89 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16819 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 25) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 89 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16884 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 93 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16885 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16887 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16891 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16894 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 93 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16896 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 59 93 10 21 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16897 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 10 21 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16903 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 40 21 = [13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16905 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 93 42 17 = [31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16998 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 121 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16999 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17001 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17002 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 121 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17003 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17009 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17081 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17084 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 125 17 104 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17085 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 17 104 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17088 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 27 125 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17089 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17168 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [541, 543, 545, 547, 549, 551, 553, 555] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 104109 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 541) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 543) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 545) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 547) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 555) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)

theorem row17169 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [542, 544, 546, 548, 550, 552, 554, 556] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 104109 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 542) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 556) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 2 from ⟨z,hi⟩)

theorem row17170 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 22 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17171 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 22 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17172 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 22 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17173 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [1, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 22 42 20 = [1, 36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17184 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [88, 89, 124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 22 10 20 = [88, 89, 124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17185 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [2, 3, 38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 22 10 20 = [2, 3, 38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17186 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [97, 98, 147, 148, 149] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 22) (i := 105) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 22 34 20 = [97, 98, 147, 148, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17234 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 30 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17235 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 30 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17240 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 30 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17241 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 22) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 30 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17311 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 22) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 54 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17316 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 22) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 54 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17317 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 22) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 54 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17392 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 62 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17393 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 62 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17395 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 62 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17396 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [123] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 62 20 42 = [123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17401 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 62 84 34 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17408 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 22) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 62 21 34 = [97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17492 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 86 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17493 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 86 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17497 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 86 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17498 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 86 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17499 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 566 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 86 40 84 = [64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17500 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [87, 123] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 86 42 20 = [87, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17522 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 565 → positive (val t A B rest) [97, 98, 148, 149] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 22) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 86 34 20 = [97, 98, 148, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17556 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [122, 147] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 94 34 84 = [122, 147] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17557 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 94 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17562 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 94 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17563 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 94 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17564 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 94 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17565 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 568 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 94 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17598 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 567 → positive (val t A B rest) [87, 97, 98, 123, 148, 149] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 22) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 94 34 20 = [87, 97, 98, 123, 148, 149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17645 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 118 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17652 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 569 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 118 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17653 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 570 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 22) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 118 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17730 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 126 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17731 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17732 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 126 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17733 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17737 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17738 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 126 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17742 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 571 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 126 21 10 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17749 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 572 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 22) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 126 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17828 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [557, 559, 561, 563, 565, 567, 569, 571] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 557) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 22) (i := 105) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 559) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 22) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 561) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 22) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 563) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 22) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 565) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 565) (rev := false) (d := 22) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 567) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 567) (rev := false) (d := 22) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 569) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 569) (rev := false) (d := 22) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 571) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 571) (rev := false) (d := 22) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 22 1 from ⟨z,hi⟩)

theorem row17829 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [558, 560, 562, 564, 566, 568, 570, 572] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 558) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 22) (i := 105) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 560) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 22) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 562) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 22) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 564) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 22) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 566) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 566) (rev := true) (d := 22) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 568) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 568) (rev := true) (d := 22) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 570) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 570) (rev := true) (d := 22) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 572) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 572) (rev := true) (d := 22) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 22 1 from ⟨z,hi⟩)

theorem row17830 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 21 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17831 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 21 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17832 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 21 104 21 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17833 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 21 104 21 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17837 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 574 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 21 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17838 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 21 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17842 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 573 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 21) (i := 106) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 21 10 21 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17932 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 29 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17933 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 29 34 21 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17934 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 575 → positive (val t A B rest) [88, 99, 102] := by
  intro hv
  have hr : Selector.realizes t A B 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 29 96 21 = [88, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17935 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 576 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 21) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 29 96 21 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17990 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 577 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 21) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 53 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17991 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 578 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 21) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 53 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18064 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 61 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18065 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 61 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18068 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 579 → positive (val t A B rest) [87, 99, 100] := by
  intro hv
  have hr : Selector.realizes t A B 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 61 21 40 = [87, 99, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18069 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 580 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 21) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 61 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18136 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 85 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18137 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 85 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18145 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 85 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18146 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 85 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18148 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 21) (i := 42) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 85 10 21 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18249 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 93 34 84 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18254 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 93 34 21 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18256 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 93 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18257 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 21) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 93 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18341 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 586 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18348 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 117 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18349 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 586 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 21) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 117 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18428 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 125 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18429 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 588 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 125 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18431 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 588 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 125 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18432 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 21) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 125 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18494 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [573, 575, 577, 579, 581, 583, 585, 587] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 21, ∀ j ∉ Joint.decode 21, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 573) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 573) (rev := false) (d := 21) (i := 106) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 106 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 575) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 575) (rev := false) (d := 21) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 577) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 577) (rev := false) (d := 21) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 579) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 579) (rev := false) (d := 21) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 581) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 21) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 583) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 21) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 585) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 21) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 587) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 21) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 21 2 from ⟨z,hi⟩)

theorem row18495 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [574, 576, 578, 580, 582, 584, 586, 588] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 21, ∀ j ∉ Joint.decode 21, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 574) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 574) (rev := true) (d := 21) (i := 106) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 106 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 576) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 576) (rev := true) (d := 21) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 578) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 578) (rev := true) (d := 21) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 580) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 580) (rev := true) (d := 21) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 582) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 21) (i := 42) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 584) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 21) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 586) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 21) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 588) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 21) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 21 2 from ⟨z,hi⟩)

theorem row18496 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 19 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18498 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 19 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18499 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 590 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18566 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 591 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 86 119 27 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18567 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 592 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18643 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 594 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 594) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18648 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 593 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 51 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18649 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 594 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 594) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18730 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 595 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 86 87 59 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18731 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 596 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18743 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 596 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18747 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 596 → positive (val t A B rest) [11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 21 34 = [11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18834 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 83 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18835 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 598 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18844 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [88, 89, 119, 120, 121] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 83 10 17 = [88, 89, 119, 120, 121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18848 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [97, 98, 137, 138, 139] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 83 34 17 = [97, 98, 137, 138, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18890 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 86 55 91 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18891 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 600 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18974 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 115 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18975 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18977 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19041 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19043 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19046 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 123 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19048 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 123 17 104 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19052 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 23 123 21 10 = [88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19053 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19057 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 21 34 = [11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19132 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [589, 591, 593, 595, 597, 599, 601, 603] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 589) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 591) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 593) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 595) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 597) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 599) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 601) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 603) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row19133 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [590, 592, 594, 596, 598, 600, 602, 604] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 590) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 592) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 594) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 594) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 596) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 598) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 600) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 602) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 604) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row19134 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 14 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19135 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19140 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 14 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19141 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 14 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19200 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [99, 151] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 30 104 20 = [99, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19201 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [13, 65] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 104 20 = [13, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19202 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [87, 122, 123] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 30 42 20 = [87, 122, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19203 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [1, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 42 20 = [1, 36, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19213 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [2, 3, 38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 30 10 20 = [2, 3, 38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19274 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 46 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19275 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19277 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19279 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 20 42 = [37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19280 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 46 84 10 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19281 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 84 10 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19284 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 46 84 40 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19287 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19288 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 46 5 42 = [90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19299 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [31, 41] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 46 68 42 = [31, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19366 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 62 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19367 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19368 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 62 68 42 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19369 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 68 42 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19410 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [87, 88, 89, 122, 123, 124, 125, 126] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 62 10 20 = [87, 88, 89, 122, 123, 124, 125, 126] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19411 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [1, 2, 3, 36, 37, 38, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 62 10 20 = [1, 2, 3, 36, 37, 38, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19450 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 78 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19451 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 614 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19453 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 614 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19454 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 78 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19455 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 614 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 78 42 68 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19524 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 94 42 84 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19525 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 616 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19526 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [124] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 94 10 84 = [124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19527 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 616 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19530 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 94 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19533 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 616 → positive (val t A B rest) [1, 37] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 42 20 = [1, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19535 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 616 → positive (val t A B rest) [31, 41] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 42 68 = [31, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19595 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19596 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 617 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 110 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19597 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19601 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19603 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19607 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19608 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 617 → positive (val t A B rest) [90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 110 5 42 = [90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19613 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 618 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19692 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 126 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19693 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19696 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 126 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19697 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19704 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 126 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19705 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19739 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 620 → positive (val t A B rest) [1, 2, 3, 37, 39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 10 20 = [1, 2, 3, 37, 39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19790 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [605, 607, 609, 611, 613, 615, 617, 619] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 605) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 607) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 609) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 611) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 613) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 615) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 617) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 619) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)

theorem row19791 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [606, 608, 610, 612, 614, 616, 618, 620] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 606) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 608) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 610) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 612) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 614) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 614) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 616) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 616) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 618) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 618) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 620) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 620) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row19792 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 621 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 13 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19793 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 622 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 622) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19798 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 621 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 13 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19799 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 622 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 622) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19859 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19861 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 21 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19864 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 29 104 5 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19865 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19871 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 10 21 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19872 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 29 42 5 = [90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19877 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 624 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 72 21 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19946 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 625 → positive (val t A B rest) [122, 150] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 45 84 40 = [122, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19947 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 626 → positive (val t A B rest) [36, 64] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 40 = [36, 64] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19949 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 626 → positive (val t A B rest) [1, 13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 21 40 = [1, 13, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20024 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 627 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 61 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20025 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 628 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20027 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 628 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20108 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 77 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20109 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20111 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20183 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20185 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20189 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [38] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 10 84 = [38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20191 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20192 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 93 40 84 = [150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20195 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 10 21 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20196 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 93 42 5 = [90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20197 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 5 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20280 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 109 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20281 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20282 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 109 5 104 = [107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20283 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20285 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [55] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 17 104 = [55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20291 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 72 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20350 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 125 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20351 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20355 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 84 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20362 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 125 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20363 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20448 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [621, 623, 625, 627, 629, 631, 633, 635] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 621) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 623) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 625) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 627) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 629) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 631) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row20449 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [622, 624, 626, 628, 630, 632, 634, 636] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 622) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 622) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 624) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 624) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 626) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 626) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 628) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 628) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 630) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 632) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row20450 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 11 84 10 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20451 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [36, 38] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 84 10 = [36, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20456 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 11 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20457 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20516 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [99, 141] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 27 104 17 = [99, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20517 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [13, 55] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 17 = [13, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20518 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 27 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20519 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20590 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 43 21 42 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20591 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20592 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 43 84 42 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20593 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 42 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20603 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20613 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [39, 40] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 20 10 = [39, 40] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20682 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 59 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20683 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20685 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [31, 36, 41] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 68 42 = [31, 36, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20764 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 75 21 10 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20765 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 21 10 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20766 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 75 21 72 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20767 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 646 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 21 72 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20822 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [87, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 91 42 17 = [87, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20823 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [1, 31, 32] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 42 17 = [1, 31, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20825 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 648 → positive (val t A B rest) [4, 36, 42] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 42 80 = [4, 36, 42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20889 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 42 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20890 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 649 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 107 21 104 = [99] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20891 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 104 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20895 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 5 104 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20901 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 650 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 10 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20978 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 123 5 104 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20979 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 104 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20988 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 123 5 42 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20989 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 652 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 42 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21066 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [637, 639, 641, 643, 645, 647, 649, 651] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 645) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 647) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 649) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 651) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row21067 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [638, 640, 642, 644, 646, 648, 650, 652] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 646) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 646) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 648) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 648) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 650) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 650) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 652) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 652) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

theorem row21068 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [99, 107] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 7 104 5 = [99, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21069 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [13, 21] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 104 5 = [13, 21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21074 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 7 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21075 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 654 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21084 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [97, 98, 104, 105, 106] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 86 127 7 34 5 = [97, 98, 104, 105, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21134 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 23 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21135 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21137 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 21 = [13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21141 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 5 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21142 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 86 111 23 104 17 = [141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21153 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [11, 15] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 72 21 = [11, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21155 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 656 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 21 = [2, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21223 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [36, 61] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 84 34 = [36, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21224 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 86 95 39 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21225 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 658 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21300 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 55 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21301 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21302 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [97, 99, 101] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 86 79 55 72 21 = [97, 99, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21303 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 660 → positive (val t A B rest) [11, 13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 72 21 = [11, 13, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21382 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [87, 90, 91] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 71 42 5 = [87, 90, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21383 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 662 → positive (val t A B rest) [1, 4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 42 5 = [1, 4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21384 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 661 → positive (val t A B rest) [117, 122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 86 63 71 42 68 = [117, 122, 127] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21440 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 663 → positive (val t A B rest) [87] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 86 47 87 42 21 = [87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21441 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 21 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21443 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 84 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21449 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 34 84 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21455 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [4, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 5 = [4, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21457 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 664 → positive (val t A B rest) [11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 34 21 = [11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21530 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 665 → positive (val t A B rest) [87, 97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 86 31 103 21 34 = [87, 97, 98] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21531 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [1, 11, 12] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 21 34 = [1, 11, 12] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21533 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 666 → positive (val t A B rest) [2, 13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 21 96 = [2, 13, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21598 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [122, 124] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 119 10 84 = [122, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21606 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 667 → positive (val t A B rest) [87, 88, 89] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 86 15 119 10 21 = [87, 88, 89] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21607 (agree : Realizes G t 104109) (rest : Nat → Prop) :
    val t A B rest 668 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 21 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21684 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [653, 655, 657, 659, 661, 663, 665, 667] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 653) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 655) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 657) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 659) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 661) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 661) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 663) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 663) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 665) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 665) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 667) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 667) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row21685 (agree : Realizes G t 104109) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [654, 656, 658, 660, 662, 664, 666, 668] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 104109 i j = true →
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
  · refine positive_of_mem (i := 654) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 654) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 656) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 656) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 658) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 658) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 660) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 660) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 662) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 662) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 664) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 664) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 666) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 666) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 668) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 668) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach104109
