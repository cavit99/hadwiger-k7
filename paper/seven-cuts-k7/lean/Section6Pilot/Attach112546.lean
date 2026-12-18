import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic112546
namespace Section6Pilot.Attach112546
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask112546 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 68, 48], [11, 4, 112], [11, 4, 48, 64], [11, 68, 16, 32], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 6, 112], [9, 6, 48, 64], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [17, 6, 72, 32], [17, 6, 8, 96], [17, 6, 8, 32, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [9, 34, 68, 16], [9, 34, 4, 80], [9, 34, 4, 16, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [17, 34, 68, 8], [17, 34, 4, 72], [17, 34, 4, 8, 64], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 141 => some ⟨false,112,15⟩
  | 142 => some ⟨true,112,15⟩
  | 143 => some ⟨false,112,13⟩
  | 144 => some ⟨true,112,13⟩
  | 145 => some ⟨false,112,11⟩
  | 146 => some ⟨true,112,11⟩
  | 147 => some ⟨false,112,9⟩
  | 148 => some ⟨true,112,9⟩
  | 149 => some ⟨false,112,7⟩
  | 150 => some ⟨true,112,7⟩
  | 151 => some ⟨false,112,5⟩
  | 152 => some ⟨true,112,5⟩
  | 153 => some ⟨false,112,3⟩
  | 154 => some ⟨true,112,3⟩
  | 155 => some ⟨false,112,1⟩
  | 156 => some ⟨true,112,1⟩
  | 157 => some ⟨false,104,23⟩
  | 158 => some ⟨true,104,23⟩
  | 159 => some ⟨false,104,21⟩
  | 160 => some ⟨true,104,21⟩
  | 161 => some ⟨false,104,19⟩
  | 162 => some ⟨true,104,19⟩
  | 163 => some ⟨false,104,17⟩
  | 164 => some ⟨true,104,17⟩
  | 165 => some ⟨false,104,7⟩
  | 166 => some ⟨true,104,7⟩
  | 167 => some ⟨false,104,5⟩
  | 168 => some ⟨true,104,5⟩
  | 169 => some ⟨false,104,3⟩
  | 170 => some ⟨true,104,3⟩
  | 171 => some ⟨false,104,1⟩
  | 172 => some ⟨true,104,1⟩
  | 173 => some ⟨false,100,27⟩
  | 174 => some ⟨true,100,27⟩
  | 175 => some ⟨false,100,25⟩
  | 176 => some ⟨true,100,25⟩
  | 177 => some ⟨false,100,19⟩
  | 178 => some ⟨true,100,19⟩
  | 179 => some ⟨false,100,17⟩
  | 180 => some ⟨true,100,17⟩
  | 181 => some ⟨false,100,11⟩
  | 182 => some ⟨true,100,11⟩
  | 183 => some ⟨false,100,9⟩
  | 184 => some ⟨true,100,9⟩
  | 185 => some ⟨false,100,3⟩
  | 186 => some ⟨true,100,3⟩
  | 187 => some ⟨false,100,1⟩
  | 188 => some ⟨true,100,1⟩
  | 189 => some ⟨false,84,43⟩
  | 190 => some ⟨true,84,43⟩
  | 191 => some ⟨false,84,41⟩
  | 192 => some ⟨true,84,41⟩
  | 193 => some ⟨false,84,35⟩
  | 194 => some ⟨true,84,35⟩
  | 195 => some ⟨false,84,33⟩
  | 196 => some ⟨true,84,33⟩
  | 197 => some ⟨false,84,11⟩
  | 198 => some ⟨true,84,11⟩
  | 199 => some ⟨false,84,9⟩
  | 200 => some ⟨true,84,9⟩
  | 201 => some ⟨false,84,3⟩
  | 202 => some ⟨true,84,3⟩
  | 203 => some ⟨false,84,1⟩
  | 204 => some ⟨true,84,1⟩
  | 205 => some ⟨false,76,51⟩
  | 206 => some ⟨true,76,51⟩
  | 207 => some ⟨false,76,49⟩
  | 208 => some ⟨true,76,49⟩
  | 209 => some ⟨false,76,35⟩
  | 210 => some ⟨true,76,35⟩
  | 211 => some ⟨false,76,33⟩
  | 212 => some ⟨true,76,33⟩
  | 213 => some ⟨false,76,19⟩
  | 214 => some ⟨true,76,19⟩
  | 215 => some ⟨false,76,17⟩
  | 216 => some ⟨true,76,17⟩
  | 217 => some ⟨false,76,3⟩
  | 218 => some ⟨true,76,3⟩
  | 219 => some ⟨false,76,1⟩
  | 220 => some ⟨true,76,1⟩
  | 221 => some ⟨false,73,54⟩
  | 222 => some ⟨true,73,54⟩
  | 223 => some ⟨false,73,50⟩
  | 224 => some ⟨true,73,50⟩
  | 225 => some ⟨false,73,38⟩
  | 226 => some ⟨true,73,38⟩
  | 227 => some ⟨false,73,34⟩
  | 228 => some ⟨true,73,34⟩
  | 229 => some ⟨false,73,22⟩
  | 230 => some ⟨true,73,22⟩
  | 231 => some ⟨false,73,18⟩
  | 232 => some ⟨true,73,18⟩
  | 233 => some ⟨false,73,6⟩
  | 234 => some ⟨true,73,6⟩
  | 235 => some ⟨false,73,2⟩
  | 236 => some ⟨true,73,2⟩
  | 237 => some ⟨false,70,57⟩
  | 238 => some ⟨true,70,57⟩
  | 239 => some ⟨false,70,49⟩
  | 240 => some ⟨true,70,49⟩
  | 241 => some ⟨false,70,41⟩
  | 242 => some ⟨true,70,41⟩
  | 243 => some ⟨false,70,33⟩
  | 244 => some ⟨true,70,33⟩
  | 245 => some ⟨false,70,25⟩
  | 246 => some ⟨true,70,25⟩
  | 247 => some ⟨false,70,17⟩
  | 248 => some ⟨true,70,17⟩
  | 249 => some ⟨false,70,9⟩
  | 250 => some ⟨true,70,9⟩
  | 251 => some ⟨false,70,1⟩
  | 252 => some ⟨true,70,1⟩
  | 253 => some ⟨false,69,58⟩
  | 254 => some ⟨true,69,58⟩
  | 255 => some ⟨false,69,50⟩
  | 256 => some ⟨true,69,50⟩
  | 257 => some ⟨false,69,42⟩
  | 258 => some ⟨true,69,42⟩
  | 259 => some ⟨false,69,34⟩
  | 260 => some ⟨true,69,34⟩
  | 261 => some ⟨false,69,26⟩
  | 262 => some ⟨true,69,26⟩
  | 263 => some ⟨false,69,18⟩
  | 264 => some ⟨true,69,18⟩
  | 265 => some ⟨false,69,10⟩
  | 266 => some ⟨true,69,10⟩
  | 267 => some ⟨false,69,2⟩
  | 268 => some ⟨true,69,2⟩
  | 269 => some ⟨false,56,71⟩
  | 270 => some ⟨true,56,71⟩
  | 271 => some ⟨false,56,69⟩
  | 272 => some ⟨true,56,69⟩
  | 273 => some ⟨false,56,67⟩
  | 274 => some ⟨true,56,67⟩
  | 275 => some ⟨false,56,65⟩
  | 276 => some ⟨true,56,65⟩
  | 277 => some ⟨false,56,7⟩
  | 278 => some ⟨true,56,7⟩
  | 279 => some ⟨false,56,5⟩
  | 280 => some ⟨true,56,5⟩
  | 281 => some ⟨false,56,3⟩
  | 282 => some ⟨true,56,3⟩
  | 283 => some ⟨false,56,1⟩
  | 284 => some ⟨true,56,1⟩
  | 285 => some ⟨false,52,75⟩
  | 286 => some ⟨true,52,75⟩
  | 287 => some ⟨false,52,73⟩
  | 288 => some ⟨true,52,73⟩
  | 289 => some ⟨false,52,67⟩
  | 290 => some ⟨true,52,67⟩
  | 291 => some ⟨false,52,65⟩
  | 292 => some ⟨true,52,65⟩
  | 293 => some ⟨false,52,11⟩
  | 294 => some ⟨true,52,11⟩
  | 295 => some ⟨false,52,9⟩
  | 296 => some ⟨true,52,9⟩
  | 297 => some ⟨false,52,3⟩
  | 298 => some ⟨true,52,3⟩
  | 299 => some ⟨false,52,1⟩
  | 300 => some ⟨true,52,1⟩
  | 301 => some ⟨false,50,77⟩
  | 302 => some ⟨true,50,77⟩
  | 303 => some ⟨false,50,73⟩
  | 304 => some ⟨true,50,73⟩
  | 305 => some ⟨false,50,69⟩
  | 306 => some ⟨true,50,69⟩
  | 307 => some ⟨false,50,65⟩
  | 308 => some ⟨true,50,65⟩
  | 309 => some ⟨false,50,13⟩
  | 310 => some ⟨true,50,13⟩
  | 311 => some ⟨false,50,9⟩
  | 312 => some ⟨true,50,9⟩
  | 313 => some ⟨false,50,5⟩
  | 314 => some ⟨true,50,5⟩
  | 315 => some ⟨false,50,1⟩
  | 316 => some ⟨true,50,1⟩
  | 317 => some ⟨false,49,78⟩
  | 318 => some ⟨true,49,78⟩
  | 319 => some ⟨false,49,74⟩
  | 320 => some ⟨true,49,74⟩
  | 321 => some ⟨false,49,70⟩
  | 322 => some ⟨true,49,70⟩
  | 323 => some ⟨false,49,66⟩
  | 324 => some ⟨true,49,66⟩
  | 325 => some ⟨false,49,14⟩
  | 326 => some ⟨true,49,14⟩
  | 327 => some ⟨false,49,10⟩
  | 328 => some ⟨true,49,10⟩
  | 329 => some ⟨false,49,6⟩
  | 330 => some ⟨true,49,6⟩
  | 331 => some ⟨false,49,2⟩
  | 332 => some ⟨true,49,2⟩
  | 333 => some ⟨false,44,83⟩
  | 334 => some ⟨true,44,83⟩
  | 335 => some ⟨false,44,81⟩
  | 336 => some ⟨true,44,81⟩
  | 337 => some ⟨false,44,67⟩
  | 338 => some ⟨true,44,67⟩
  | 339 => some ⟨false,44,65⟩
  | 340 => some ⟨true,44,65⟩
  | 341 => some ⟨false,44,19⟩
  | 342 => some ⟨true,44,19⟩
  | 343 => some ⟨false,44,17⟩
  | 344 => some ⟨true,44,17⟩
  | 345 => some ⟨false,44,3⟩
  | 346 => some ⟨true,44,3⟩
  | 347 => some ⟨false,44,1⟩
  | 348 => some ⟨true,44,1⟩
  | 349 => some ⟨false,42,85⟩
  | 350 => some ⟨true,42,85⟩
  | 351 => some ⟨false,42,81⟩
  | 352 => some ⟨true,42,81⟩
  | 353 => some ⟨false,42,69⟩
  | 354 => some ⟨true,42,69⟩
  | 355 => some ⟨false,42,65⟩
  | 356 => some ⟨true,42,65⟩
  | 357 => some ⟨false,42,21⟩
  | 358 => some ⟨true,42,21⟩
  | 359 => some ⟨false,42,17⟩
  | 360 => some ⟨true,42,17⟩
  | 361 => some ⟨false,42,5⟩
  | 362 => some ⟨true,42,5⟩
  | 363 => some ⟨false,42,1⟩
  | 364 => some ⟨true,42,1⟩
  | 365 => some ⟨false,41,86⟩
  | 366 => some ⟨true,41,86⟩
  | 367 => some ⟨false,41,82⟩
  | 368 => some ⟨true,41,82⟩
  | 369 => some ⟨false,41,70⟩
  | 370 => some ⟨true,41,70⟩
  | 371 => some ⟨false,41,66⟩
  | 372 => some ⟨true,41,66⟩
  | 373 => some ⟨false,41,22⟩
  | 374 => some ⟨true,41,22⟩
  | 375 => some ⟨false,41,18⟩
  | 376 => some ⟨true,41,18⟩
  | 377 => some ⟨false,41,6⟩
  | 378 => some ⟨true,41,6⟩
  | 379 => some ⟨false,41,2⟩
  | 380 => some ⟨true,41,2⟩
  | 381 => some ⟨false,38,89⟩
  | 382 => some ⟨true,38,89⟩
  | 383 => some ⟨false,38,81⟩
  | 384 => some ⟨true,38,81⟩
  | 385 => some ⟨false,38,73⟩
  | 386 => some ⟨true,38,73⟩
  | 387 => some ⟨false,38,65⟩
  | 388 => some ⟨true,38,65⟩
  | 389 => some ⟨false,38,25⟩
  | 390 => some ⟨true,38,25⟩
  | 391 => some ⟨false,38,17⟩
  | 392 => some ⟨true,38,17⟩
  | 393 => some ⟨false,38,9⟩
  | 394 => some ⟨true,38,9⟩
  | 395 => some ⟨false,38,1⟩
  | 396 => some ⟨true,38,1⟩
  | 397 => some ⟨false,37,90⟩
  | 398 => some ⟨true,37,90⟩
  | 399 => some ⟨false,37,82⟩
  | 400 => some ⟨true,37,82⟩
  | 401 => some ⟨false,37,74⟩
  | 402 => some ⟨true,37,74⟩
  | 403 => some ⟨false,37,66⟩
  | 404 => some ⟨true,37,66⟩
  | 405 => some ⟨false,37,26⟩
  | 406 => some ⟨true,37,26⟩
  | 407 => some ⟨false,37,18⟩
  | 408 => some ⟨true,37,18⟩
  | 409 => some ⟨false,37,10⟩
  | 410 => some ⟨true,37,10⟩
  | 411 => some ⟨false,37,2⟩
  | 412 => some ⟨true,37,2⟩
  | 413 => some ⟨false,28,99⟩
  | 414 => some ⟨true,28,99⟩
  | 415 => some ⟨false,28,97⟩
  | 416 => some ⟨true,28,97⟩
  | 417 => some ⟨false,28,67⟩
  | 418 => some ⟨true,28,67⟩
  | 419 => some ⟨false,28,65⟩
  | 420 => some ⟨true,28,65⟩
  | 421 => some ⟨false,28,35⟩
  | 422 => some ⟨true,28,35⟩
  | 423 => some ⟨false,28,33⟩
  | 424 => some ⟨true,28,33⟩
  | 425 => some ⟨false,28,3⟩
  | 426 => some ⟨true,28,3⟩
  | 427 => some ⟨false,28,1⟩
  | 428 => some ⟨true,28,1⟩
  | 429 => some ⟨false,25,102⟩
  | 430 => some ⟨true,25,102⟩
  | 431 => some ⟨false,25,98⟩
  | 432 => some ⟨true,25,98⟩
  | 433 => some ⟨false,25,70⟩
  | 434 => some ⟨true,25,70⟩
  | 435 => some ⟨false,25,66⟩
  | 436 => some ⟨true,25,66⟩
  | 437 => some ⟨false,25,38⟩
  | 438 => some ⟨true,25,38⟩
  | 439 => some ⟨false,25,34⟩
  | 440 => some ⟨true,25,34⟩
  | 441 => some ⟨false,25,6⟩
  | 442 => some ⟨true,25,6⟩
  | 443 => some ⟨false,25,2⟩
  | 444 => some ⟨true,25,2⟩
  | 445 => some ⟨false,22,105⟩
  | 446 => some ⟨true,22,105⟩
  | 447 => some ⟨false,22,97⟩
  | 448 => some ⟨true,22,97⟩
  | 449 => some ⟨false,22,73⟩
  | 450 => some ⟨true,22,73⟩
  | 451 => some ⟨false,22,65⟩
  | 452 => some ⟨true,22,65⟩
  | 453 => some ⟨false,22,41⟩
  | 454 => some ⟨true,22,41⟩
  | 455 => some ⟨false,22,33⟩
  | 456 => some ⟨true,22,33⟩
  | 457 => some ⟨false,22,9⟩
  | 458 => some ⟨true,22,9⟩
  | 459 => some ⟨false,22,1⟩
  | 460 => some ⟨true,22,1⟩
  | 461 => some ⟨false,21,106⟩
  | 462 => some ⟨true,21,106⟩
  | 463 => some ⟨false,21,98⟩
  | 464 => some ⟨true,21,98⟩
  | 465 => some ⟨false,21,74⟩
  | 466 => some ⟨true,21,74⟩
  | 467 => some ⟨false,21,66⟩
  | 468 => some ⟨true,21,66⟩
  | 469 => some ⟨false,21,42⟩
  | 470 => some ⟨true,21,42⟩
  | 471 => some ⟨false,21,34⟩
  | 472 => some ⟨true,21,34⟩
  | 473 => some ⟨false,21,10⟩
  | 474 => some ⟨true,21,10⟩
  | 475 => some ⟨false,21,2⟩
  | 476 => some ⟨true,21,2⟩
  | 477 => some ⟨false,14,113⟩
  | 478 => some ⟨true,14,113⟩
  | 479 => some ⟨false,14,97⟩
  | 480 => some ⟨true,14,97⟩
  | 481 => some ⟨false,14,81⟩
  | 482 => some ⟨true,14,81⟩
  | 483 => some ⟨false,14,65⟩
  | 484 => some ⟨true,14,65⟩
  | 485 => some ⟨false,14,49⟩
  | 486 => some ⟨true,14,49⟩
  | 487 => some ⟨false,14,33⟩
  | 488 => some ⟨true,14,33⟩
  | 489 => some ⟨false,14,17⟩
  | 490 => some ⟨true,14,17⟩
  | 491 => some ⟨false,14,1⟩
  | 492 => some ⟨true,14,1⟩
  | 493 => some ⟨false,13,114⟩
  | 494 => some ⟨true,13,114⟩
  | 495 => some ⟨false,13,98⟩
  | 496 => some ⟨true,13,98⟩
  | 497 => some ⟨false,13,82⟩
  | 498 => some ⟨true,13,82⟩
  | 499 => some ⟨false,13,66⟩
  | 500 => some ⟨true,13,66⟩
  | 501 => some ⟨false,13,50⟩
  | 502 => some ⟨true,13,50⟩
  | 503 => some ⟨false,13,34⟩
  | 504 => some ⟨true,13,34⟩
  | 505 => some ⟨false,13,18⟩
  | 506 => some ⟨true,13,18⟩
  | 507 => some ⟨false,13,2⟩
  | 508 => some ⟨true,13,2⟩
  | 509 => some ⟨false,11,116⟩
  | 510 => some ⟨true,11,116⟩
  | 511 => some ⟨false,11,100⟩
  | 512 => some ⟨true,11,100⟩
  | 513 => some ⟨false,11,84⟩
  | 514 => some ⟨true,11,84⟩
  | 515 => some ⟨false,11,68⟩
  | 516 => some ⟨true,11,68⟩
  | 517 => some ⟨false,11,52⟩
  | 518 => some ⟨true,11,52⟩
  | 519 => some ⟨false,11,36⟩
  | 520 => some ⟨true,11,36⟩
  | 521 => some ⟨false,11,20⟩
  | 522 => some ⟨true,11,20⟩
  | 523 => some ⟨false,11,4⟩
  | 524 => some ⟨true,11,4⟩
  | 525 => some ⟨false,7,120⟩
  | 526 => some ⟨true,7,120⟩
  | 527 => some ⟨false,7,104⟩
  | 528 => some ⟨true,7,104⟩
  | 529 => some ⟨false,7,88⟩
  | 530 => some ⟨true,7,88⟩
  | 531 => some ⟨false,7,72⟩
  | 532 => some ⟨true,7,72⟩
  | 533 => some ⟨false,7,56⟩
  | 534 => some ⟨true,7,56⟩
  | 535 => some ⟨false,7,40⟩
  | 536 => some ⟨true,7,40⟩
  | 537 => some ⟨false,7,24⟩
  | 538 => some ⟨true,7,24⟩
  | 539 => some ⟨false,7,8⟩
  | 540 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 70, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row354 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 141 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 141) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 112 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row355 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row361 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 3 112 = [10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row367 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row438 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 143 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 143) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 70 125 114 9 112 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row439 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row500 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 145 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 116 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row501 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row507 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row513 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row610 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 70 121 118 9 112 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row611 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row714 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 70 119 120 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row715 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [2, 10] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 112 = [2, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row718 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [75, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 70 119 120 3 80 = [75, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row719 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [5, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 3 80 = [5, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row792 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 70 117 122 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row793 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row870 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 70 115 124 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row871 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [2, 10] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 112 = [2, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row874 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [75, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 70 115 124 3 80 = [75, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row875 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [5, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 80 = [5, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row876 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [76, 85] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 70 115 124 3 96 = [76, 85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row877 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [6, 15] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 96 = [6, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row950 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 70 113 126 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row951 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1032 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [141, 143, 145, 147, 149, 151, 153, 155] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 141) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 141) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 143) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 143) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 145) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 145) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 147) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 149) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 151) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 153) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 155) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row1033 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [142, 144, 146, 148, 150, 152, 154, 156] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 142) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 144) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 146) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 148) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 150) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 152) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 154) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 156) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row1034 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 104 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1035 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1104 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 70 125 106 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1105 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1200 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 108 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1201 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 162 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1282 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 163 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 70 121 110 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1416 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 165 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 70 111 120 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1421 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 166 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1506 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 167 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 70 109 122 9 112 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1507 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 168 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1570 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 169 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 70 107 124 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1575 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 170 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 11 96 = [6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1652 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 171 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 70 105 126 9 112 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1653 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 172 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1722 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [157, 159, 161, 163, 165, 167, 169, 171] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 157) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 159) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 161) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 163) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 163) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 165) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 165) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 167) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 167) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 169) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 169) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 171) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 171) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row1723 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [158, 160, 162, 164, 166, 168, 170, 172] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 158) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 160) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 162) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 164) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 164) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 166) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 168) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 170) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 172) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row3700 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 73 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3701 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 73 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3776 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 77 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3777 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 77 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3856 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 70 111 89 11 80 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3857 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 89 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3968 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 70 107 93 11 80 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3969 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 93 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4056 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 70 95 105 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4057 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 105 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4132 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 70 91 109 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4133 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 109 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4190 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 70 79 121 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4191 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 73) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 121 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4306 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 70 75 125 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4307 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 125 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4376 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [221, 223, 225, 227, 229, 231, 233, 235] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 73 2 from ⟨z,hi⟩)

theorem row4377 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [222, 224, 226, 228, 230, 232, 234, 236] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 73) (i := 54) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 73) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 73) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 73) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 230) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 73) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 232) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 73) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 234) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 73) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 236) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 73) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)

theorem row5736 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 56 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5737 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 56) (i := 71) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 56 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5796 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 70 125 58 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5797 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 58 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5874 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 60 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5875 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 56) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 60 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5928 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 70 121 62 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5929 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 62 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6014 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 70 63 120 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6015 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6027 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 56) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 120 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6105 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 56) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 61 122 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6168 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 70 59 124 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6169 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6181 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 56) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 124 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6275 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 56) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 57 126 9 112 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6368 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [269, 271, 273, 275, 277, 279, 281, 283] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112546 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 56) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 56).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 56 →
      (univ \ Joint.decode 56).min' (by decide) ∈ J →
      ∃ i ∈ ([71, 69, 67, 65, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)

theorem row6369 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [270, 272, 274, 276, 278, 280, 282, 284] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 56) (i := 71) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 56) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 56) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 56) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 56) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 56) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 56) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 56) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)

theorem row6972 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 50 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6973 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 50) (i := 77) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 50 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7050 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 54 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7051 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 54 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7132 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 70 119 58 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7133 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 58 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7210 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 70 115 62 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7211 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 62 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7266 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 70 63 114 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7273 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 3 112 = [10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7279 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 114 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7336 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 70 59 118 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7343 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 118 3 112 = [10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7452 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 70 55 122 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7453 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [2, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 122 3 112 = [2, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7542 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 70 51 126 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7543 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [2, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 126 3 112 = [2, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7652 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [301, 303, 305, 307, 309, 311, 313, 315] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 112546 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)

theorem row7653 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [302, 304, 306, 308, 310, 312, 314, 316] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 112546 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 50) (i := 77) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 50) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 50) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 50) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 50) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 50) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)

theorem row7655 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7730 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 53 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7731 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7794 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 70 119 57 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7795 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7882 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 70 115 61 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7883 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 324 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7934 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 70 63 113 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7935 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8010 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 70 59 117 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8108 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 70 55 121 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8220 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [72, 80] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 70 51 125 3 112 = [72, 80] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8221 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [2, 10] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 3 112 = [2, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8320 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [317, 319, 321, 323, 325, 327, 329, 331] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row8321 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [318, 320, 322, 324, 326, 328, 330, 332] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 324) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 324) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row8876 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 42 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8877 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 350 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 42 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row8950 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [72, 116] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 46 112 10 = [72, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8951 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 352 → positive (val t A B rest) [2, 46] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 46 112 10 = [2, 46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9028 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 70 111 58 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9029 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 354 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 58 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9104 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 70 107 62 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9105 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 356 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 62 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9170 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 70 63 106 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9171 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 358 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 106 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9402 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 70 47 122 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9478 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 70 43 126 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9491 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 126 10 112 = [46] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9564 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [349, 351, 353, 355, 357, 359, 361, 363] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row9565 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [350, 352, 354, 356, 358, 360, 362, 364] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 112546 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 350) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 350) (rev := true) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 352) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 352) (rev := true) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 354) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 354) (rev := true) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 356) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 356) (rev := true) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 358) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 358) (rev := true) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 360) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 360) (rev := true) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 362) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 362) (rev := true) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 42 1 from ⟨z,hi⟩)

theorem row9569 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9628 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 45 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9629 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9677 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9775 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10008 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 70 47 121 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10009 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10110 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 70 43 125 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10111 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10198 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [365, 367, 369, 371, 373, 375, 377, 379] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row10199 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [366, 368, 370, 372, 374, 376, 378, 380] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)

theorem row12008 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 25 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12009 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 25) (i := 102) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 25 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12082 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [72, 87, 106] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 70 123 29 112 9 = [72, 87, 106] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12083 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [2, 17, 36] := by
  intro hv
  have hr : Selector.realizes t B A 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 25) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 29 112 9 = [2, 17, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12140 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 70 95 57 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12141 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 25) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 57 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12230 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 70 91 61 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12231 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 25) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 61 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12496 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 70 31 121 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12497 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 25) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 121 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12594 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 70 27 125 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12595 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 25) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 27 125 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12670 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [429, 431, 433, 435, 437, 439, 441, 443] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 429) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)

theorem row12671 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [430, 432, 434, 436, 438, 440, 442, 444] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 430) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 25) (i := 102) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 25) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 25) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 25) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 25) (i := 38) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 25) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 25) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 25) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 25 2 from ⟨z,hi⟩)

theorem row15184 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 70 127 11 112 11 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15185 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 11 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15350 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 70 95 43 80 11 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15351 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 80 11 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15356 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [80, 84] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 70 95 43 80 3 = [80, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15357 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [10, 14] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 80 3 = [10, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15434 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 70 79 59 11 48 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15435 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15552 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [71, 72, 73] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 70 63 75 48 11 = [71, 72, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15616 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [72, 75] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 70 47 91 11 80 = [72, 75] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15617 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15620 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [80, 84] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 70 47 91 3 80 = [80, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15621 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [10, 14] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 3 80 = [10, 14] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15692 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [72, 76] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 70 31 107 11 96 = [72, 76] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15693 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15696 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [80, 85] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 70 31 107 3 96 = [80, 85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15697 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [10, 15] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 3 96 = [10, 15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15770 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [72] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 70 15 123 11 112 = [72] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15771 (agree : Realizes G t 112546) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 112 = [2] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15862 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [509, 511, 513, 515, 517, 519, 521, 523] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 515) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row15863 (agree : Realizes G t 112546) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [510, 512, 514, 516, 518, 520, 522, 524] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 112546 i j = true →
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
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach112546
