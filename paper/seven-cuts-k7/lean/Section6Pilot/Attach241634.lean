import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic241634
namespace Section6Pilot.Attach241634
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask241634 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 36, 80], [11, 36, 16, 64], [11, 4, 112], [11, 4, 48, 64], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [3, 36, 72, 16], [3, 36, 8, 80], [3, 36, 8, 16, 64], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 6, 112], [9, 6, 48, 64], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [9, 2, 36, 80], [9, 2, 36, 16, 64], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [1, 10, 36, 80], [1, 10, 36, 16, 64], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [1, 2, 36, 72, 16], [1, 2, 36, 8, 80], [1, 2, 36, 8, 16, 64], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 105 => some ⟨false,112,15⟩
  | 106 => some ⟨true,112,15⟩
  | 107 => some ⟨false,112,13⟩
  | 108 => some ⟨true,112,13⟩
  | 109 => some ⟨false,112,11⟩
  | 110 => some ⟨true,112,11⟩
  | 111 => some ⟨false,112,9⟩
  | 112 => some ⟨true,112,9⟩
  | 113 => some ⟨false,112,7⟩
  | 114 => some ⟨true,112,7⟩
  | 115 => some ⟨false,112,5⟩
  | 116 => some ⟨true,112,5⟩
  | 117 => some ⟨false,112,3⟩
  | 118 => some ⟨true,112,3⟩
  | 119 => some ⟨false,112,1⟩
  | 120 => some ⟨true,112,1⟩
  | 121 => some ⟨false,100,27⟩
  | 122 => some ⟨true,100,27⟩
  | 123 => some ⟨false,100,25⟩
  | 124 => some ⟨true,100,25⟩
  | 125 => some ⟨false,100,19⟩
  | 126 => some ⟨true,100,19⟩
  | 127 => some ⟨false,100,17⟩
  | 128 => some ⟨true,100,17⟩
  | 129 => some ⟨false,100,11⟩
  | 130 => some ⟨true,100,11⟩
  | 131 => some ⟨false,100,9⟩
  | 132 => some ⟨true,100,9⟩
  | 133 => some ⟨false,100,3⟩
  | 134 => some ⟨true,100,3⟩
  | 135 => some ⟨false,100,1⟩
  | 136 => some ⟨true,100,1⟩
  | 137 => some ⟨false,88,39⟩
  | 138 => some ⟨true,88,39⟩
  | 139 => some ⟨false,88,37⟩
  | 140 => some ⟨true,88,37⟩
  | 141 => some ⟨false,88,35⟩
  | 142 => some ⟨true,88,35⟩
  | 143 => some ⟨false,88,33⟩
  | 144 => some ⟨true,88,33⟩
  | 145 => some ⟨false,88,7⟩
  | 146 => some ⟨true,88,7⟩
  | 147 => some ⟨false,88,5⟩
  | 148 => some ⟨true,88,5⟩
  | 149 => some ⟨false,88,3⟩
  | 150 => some ⟨true,88,3⟩
  | 151 => some ⟨false,88,1⟩
  | 152 => some ⟨true,88,1⟩
  | 153 => some ⟨false,84,43⟩
  | 154 => some ⟨true,84,43⟩
  | 155 => some ⟨false,84,41⟩
  | 156 => some ⟨true,84,41⟩
  | 157 => some ⟨false,84,35⟩
  | 158 => some ⟨true,84,35⟩
  | 159 => some ⟨false,84,33⟩
  | 160 => some ⟨true,84,33⟩
  | 161 => some ⟨false,84,11⟩
  | 162 => some ⟨true,84,11⟩
  | 163 => some ⟨false,84,9⟩
  | 164 => some ⟨true,84,9⟩
  | 165 => some ⟨false,84,3⟩
  | 166 => some ⟨true,84,3⟩
  | 167 => some ⟨false,84,1⟩
  | 168 => some ⟨true,84,1⟩
  | 169 => some ⟨false,82,45⟩
  | 170 => some ⟨true,82,45⟩
  | 171 => some ⟨false,82,41⟩
  | 172 => some ⟨true,82,41⟩
  | 173 => some ⟨false,82,37⟩
  | 174 => some ⟨true,82,37⟩
  | 175 => some ⟨false,82,33⟩
  | 176 => some ⟨true,82,33⟩
  | 177 => some ⟨false,82,13⟩
  | 178 => some ⟨true,82,13⟩
  | 179 => some ⟨false,82,9⟩
  | 180 => some ⟨true,82,9⟩
  | 181 => some ⟨false,82,5⟩
  | 182 => some ⟨true,82,5⟩
  | 183 => some ⟨false,82,1⟩
  | 184 => some ⟨true,82,1⟩
  | 185 => some ⟨false,81,46⟩
  | 186 => some ⟨true,81,46⟩
  | 187 => some ⟨false,81,42⟩
  | 188 => some ⟨true,81,42⟩
  | 189 => some ⟨false,81,38⟩
  | 190 => some ⟨true,81,38⟩
  | 191 => some ⟨false,81,34⟩
  | 192 => some ⟨true,81,34⟩
  | 193 => some ⟨false,81,14⟩
  | 194 => some ⟨true,81,14⟩
  | 195 => some ⟨false,81,10⟩
  | 196 => some ⟨true,81,10⟩
  | 197 => some ⟨false,81,6⟩
  | 198 => some ⟨true,81,6⟩
  | 199 => some ⟨false,81,2⟩
  | 200 => some ⟨true,81,2⟩
  | 201 => some ⟨false,76,51⟩
  | 202 => some ⟨true,76,51⟩
  | 203 => some ⟨false,76,49⟩
  | 204 => some ⟨true,76,49⟩
  | 205 => some ⟨false,76,35⟩
  | 206 => some ⟨true,76,35⟩
  | 207 => some ⟨false,76,33⟩
  | 208 => some ⟨true,76,33⟩
  | 209 => some ⟨false,76,19⟩
  | 210 => some ⟨true,76,19⟩
  | 211 => some ⟨false,76,17⟩
  | 212 => some ⟨true,76,17⟩
  | 213 => some ⟨false,76,3⟩
  | 214 => some ⟨true,76,3⟩
  | 215 => some ⟨false,76,1⟩
  | 216 => some ⟨true,76,1⟩
  | 217 => some ⟨false,73,54⟩
  | 218 => some ⟨true,73,54⟩
  | 219 => some ⟨false,73,50⟩
  | 220 => some ⟨true,73,50⟩
  | 221 => some ⟨false,73,38⟩
  | 222 => some ⟨true,73,38⟩
  | 223 => some ⟨false,73,34⟩
  | 224 => some ⟨true,73,34⟩
  | 225 => some ⟨false,73,22⟩
  | 226 => some ⟨true,73,22⟩
  | 227 => some ⟨false,73,18⟩
  | 228 => some ⟨true,73,18⟩
  | 229 => some ⟨false,73,6⟩
  | 230 => some ⟨true,73,6⟩
  | 231 => some ⟨false,73,2⟩
  | 232 => some ⟨true,73,2⟩
  | 233 => some ⟨false,70,57⟩
  | 234 => some ⟨true,70,57⟩
  | 235 => some ⟨false,70,49⟩
  | 236 => some ⟨true,70,49⟩
  | 237 => some ⟨false,70,41⟩
  | 238 => some ⟨true,70,41⟩
  | 239 => some ⟨false,70,33⟩
  | 240 => some ⟨true,70,33⟩
  | 241 => some ⟨false,70,25⟩
  | 242 => some ⟨true,70,25⟩
  | 243 => some ⟨false,70,17⟩
  | 244 => some ⟨true,70,17⟩
  | 245 => some ⟨false,70,9⟩
  | 246 => some ⟨true,70,9⟩
  | 247 => some ⟨false,70,1⟩
  | 248 => some ⟨true,70,1⟩
  | 249 => some ⟨false,69,58⟩
  | 250 => some ⟨true,69,58⟩
  | 251 => some ⟨false,69,50⟩
  | 252 => some ⟨true,69,50⟩
  | 253 => some ⟨false,69,42⟩
  | 254 => some ⟨true,69,42⟩
  | 255 => some ⟨false,69,34⟩
  | 256 => some ⟨true,69,34⟩
  | 257 => some ⟨false,69,26⟩
  | 258 => some ⟨true,69,26⟩
  | 259 => some ⟨false,69,18⟩
  | 260 => some ⟨true,69,18⟩
  | 261 => some ⟨false,69,10⟩
  | 262 => some ⟨true,69,10⟩
  | 263 => some ⟨false,69,2⟩
  | 264 => some ⟨true,69,2⟩
  | 265 => some ⟨false,52,75⟩
  | 266 => some ⟨true,52,75⟩
  | 267 => some ⟨false,52,73⟩
  | 268 => some ⟨true,52,73⟩
  | 269 => some ⟨false,52,67⟩
  | 270 => some ⟨true,52,67⟩
  | 271 => some ⟨false,52,65⟩
  | 272 => some ⟨true,52,65⟩
  | 273 => some ⟨false,52,11⟩
  | 274 => some ⟨true,52,11⟩
  | 275 => some ⟨false,52,9⟩
  | 276 => some ⟨true,52,9⟩
  | 277 => some ⟨false,52,3⟩
  | 278 => some ⟨true,52,3⟩
  | 279 => some ⟨false,52,1⟩
  | 280 => some ⟨true,52,1⟩
  | 281 => some ⟨false,49,78⟩
  | 282 => some ⟨true,49,78⟩
  | 283 => some ⟨false,49,74⟩
  | 284 => some ⟨true,49,74⟩
  | 285 => some ⟨false,49,70⟩
  | 286 => some ⟨true,49,70⟩
  | 287 => some ⟨false,49,66⟩
  | 288 => some ⟨true,49,66⟩
  | 289 => some ⟨false,49,14⟩
  | 290 => some ⟨true,49,14⟩
  | 291 => some ⟨false,49,10⟩
  | 292 => some ⟨true,49,10⟩
  | 293 => some ⟨false,49,6⟩
  | 294 => some ⟨true,49,6⟩
  | 295 => some ⟨false,49,2⟩
  | 296 => some ⟨true,49,2⟩
  | 297 => some ⟨false,44,83⟩
  | 298 => some ⟨true,44,83⟩
  | 299 => some ⟨false,44,81⟩
  | 300 => some ⟨true,44,81⟩
  | 301 => some ⟨false,44,67⟩
  | 302 => some ⟨true,44,67⟩
  | 303 => some ⟨false,44,65⟩
  | 304 => some ⟨true,44,65⟩
  | 305 => some ⟨false,44,19⟩
  | 306 => some ⟨true,44,19⟩
  | 307 => some ⟨false,44,17⟩
  | 308 => some ⟨true,44,17⟩
  | 309 => some ⟨false,44,3⟩
  | 310 => some ⟨true,44,3⟩
  | 311 => some ⟨false,44,1⟩
  | 312 => some ⟨true,44,1⟩
  | 313 => some ⟨false,41,86⟩
  | 314 => some ⟨true,41,86⟩
  | 315 => some ⟨false,41,82⟩
  | 316 => some ⟨true,41,82⟩
  | 317 => some ⟨false,41,70⟩
  | 318 => some ⟨true,41,70⟩
  | 319 => some ⟨false,41,66⟩
  | 320 => some ⟨true,41,66⟩
  | 321 => some ⟨false,41,22⟩
  | 322 => some ⟨true,41,22⟩
  | 323 => some ⟨false,41,18⟩
  | 324 => some ⟨true,41,18⟩
  | 325 => some ⟨false,41,6⟩
  | 326 => some ⟨true,41,6⟩
  | 327 => some ⟨false,41,2⟩
  | 328 => some ⟨true,41,2⟩
  | 329 => some ⟨false,38,89⟩
  | 330 => some ⟨true,38,89⟩
  | 331 => some ⟨false,38,81⟩
  | 332 => some ⟨true,38,81⟩
  | 333 => some ⟨false,38,73⟩
  | 334 => some ⟨true,38,73⟩
  | 335 => some ⟨false,38,65⟩
  | 336 => some ⟨true,38,65⟩
  | 337 => some ⟨false,38,25⟩
  | 338 => some ⟨true,38,25⟩
  | 339 => some ⟨false,38,17⟩
  | 340 => some ⟨true,38,17⟩
  | 341 => some ⟨false,38,9⟩
  | 342 => some ⟨true,38,9⟩
  | 343 => some ⟨false,38,1⟩
  | 344 => some ⟨true,38,1⟩
  | 345 => some ⟨false,37,90⟩
  | 346 => some ⟨true,37,90⟩
  | 347 => some ⟨false,37,82⟩
  | 348 => some ⟨true,37,82⟩
  | 349 => some ⟨false,37,74⟩
  | 350 => some ⟨true,37,74⟩
  | 351 => some ⟨false,37,66⟩
  | 352 => some ⟨true,37,66⟩
  | 353 => some ⟨false,37,26⟩
  | 354 => some ⟨true,37,26⟩
  | 355 => some ⟨false,37,18⟩
  | 356 => some ⟨true,37,18⟩
  | 357 => some ⟨false,37,10⟩
  | 358 => some ⟨true,37,10⟩
  | 359 => some ⟨false,37,2⟩
  | 360 => some ⟨true,37,2⟩
  | 361 => some ⟨false,28,99⟩
  | 362 => some ⟨true,28,99⟩
  | 363 => some ⟨false,28,97⟩
  | 364 => some ⟨true,28,97⟩
  | 365 => some ⟨false,28,67⟩
  | 366 => some ⟨true,28,67⟩
  | 367 => some ⟨false,28,65⟩
  | 368 => some ⟨true,28,65⟩
  | 369 => some ⟨false,28,35⟩
  | 370 => some ⟨true,28,35⟩
  | 371 => some ⟨false,28,33⟩
  | 372 => some ⟨true,28,33⟩
  | 373 => some ⟨false,28,3⟩
  | 374 => some ⟨true,28,3⟩
  | 375 => some ⟨false,28,1⟩
  | 376 => some ⟨true,28,1⟩
  | 377 => some ⟨false,25,102⟩
  | 378 => some ⟨true,25,102⟩
  | 379 => some ⟨false,25,98⟩
  | 380 => some ⟨true,25,98⟩
  | 381 => some ⟨false,25,70⟩
  | 382 => some ⟨true,25,70⟩
  | 383 => some ⟨false,25,66⟩
  | 384 => some ⟨true,25,66⟩
  | 385 => some ⟨false,25,38⟩
  | 386 => some ⟨true,25,38⟩
  | 387 => some ⟨false,25,34⟩
  | 388 => some ⟨true,25,34⟩
  | 389 => some ⟨false,25,6⟩
  | 390 => some ⟨true,25,6⟩
  | 391 => some ⟨false,25,2⟩
  | 392 => some ⟨true,25,2⟩
  | 393 => some ⟨false,22,105⟩
  | 394 => some ⟨true,22,105⟩
  | 395 => some ⟨false,22,97⟩
  | 396 => some ⟨true,22,97⟩
  | 397 => some ⟨false,22,73⟩
  | 398 => some ⟨true,22,73⟩
  | 399 => some ⟨false,22,65⟩
  | 400 => some ⟨true,22,65⟩
  | 401 => some ⟨false,22,41⟩
  | 402 => some ⟨true,22,41⟩
  | 403 => some ⟨false,22,33⟩
  | 404 => some ⟨true,22,33⟩
  | 405 => some ⟨false,22,9⟩
  | 406 => some ⟨true,22,9⟩
  | 407 => some ⟨false,22,1⟩
  | 408 => some ⟨true,22,1⟩
  | 409 => some ⟨false,21,106⟩
  | 410 => some ⟨true,21,106⟩
  | 411 => some ⟨false,21,98⟩
  | 412 => some ⟨true,21,98⟩
  | 413 => some ⟨false,21,74⟩
  | 414 => some ⟨true,21,74⟩
  | 415 => some ⟨false,21,66⟩
  | 416 => some ⟨true,21,66⟩
  | 417 => some ⟨false,21,42⟩
  | 418 => some ⟨true,21,42⟩
  | 419 => some ⟨false,21,34⟩
  | 420 => some ⟨true,21,34⟩
  | 421 => some ⟨false,21,10⟩
  | 422 => some ⟨true,21,10⟩
  | 423 => some ⟨false,21,2⟩
  | 424 => some ⟨true,21,2⟩
  | 425 => some ⟨false,19,108⟩
  | 426 => some ⟨true,19,108⟩
  | 427 => some ⟨false,19,100⟩
  | 428 => some ⟨true,19,100⟩
  | 429 => some ⟨false,19,76⟩
  | 430 => some ⟨true,19,76⟩
  | 431 => some ⟨false,19,68⟩
  | 432 => some ⟨true,19,68⟩
  | 433 => some ⟨false,19,44⟩
  | 434 => some ⟨true,19,44⟩
  | 435 => some ⟨false,19,36⟩
  | 436 => some ⟨true,19,36⟩
  | 437 => some ⟨false,19,12⟩
  | 438 => some ⟨true,19,12⟩
  | 439 => some ⟨false,19,4⟩
  | 440 => some ⟨true,19,4⟩
  | 441 => some ⟨false,14,113⟩
  | 442 => some ⟨true,14,113⟩
  | 443 => some ⟨false,14,97⟩
  | 444 => some ⟨true,14,97⟩
  | 445 => some ⟨false,14,81⟩
  | 446 => some ⟨true,14,81⟩
  | 447 => some ⟨false,14,65⟩
  | 448 => some ⟨true,14,65⟩
  | 449 => some ⟨false,14,49⟩
  | 450 => some ⟨true,14,49⟩
  | 451 => some ⟨false,14,33⟩
  | 452 => some ⟨true,14,33⟩
  | 453 => some ⟨false,14,17⟩
  | 454 => some ⟨true,14,17⟩
  | 455 => some ⟨false,14,1⟩
  | 456 => some ⟨true,14,1⟩
  | 457 => some ⟨false,13,114⟩
  | 458 => some ⟨true,13,114⟩
  | 459 => some ⟨false,13,98⟩
  | 460 => some ⟨true,13,98⟩
  | 461 => some ⟨false,13,82⟩
  | 462 => some ⟨true,13,82⟩
  | 463 => some ⟨false,13,66⟩
  | 464 => some ⟨true,13,66⟩
  | 465 => some ⟨false,13,50⟩
  | 466 => some ⟨true,13,50⟩
  | 467 => some ⟨false,13,34⟩
  | 468 => some ⟨true,13,34⟩
  | 469 => some ⟨false,13,18⟩
  | 470 => some ⟨true,13,18⟩
  | 471 => some ⟨false,13,2⟩
  | 472 => some ⟨true,13,2⟩
  | 473 => some ⟨false,11,116⟩
  | 474 => some ⟨true,11,116⟩
  | 475 => some ⟨false,11,100⟩
  | 476 => some ⟨true,11,100⟩
  | 477 => some ⟨false,11,84⟩
  | 478 => some ⟨true,11,84⟩
  | 479 => some ⟨false,11,68⟩
  | 480 => some ⟨true,11,68⟩
  | 481 => some ⟨false,11,52⟩
  | 482 => some ⟨true,11,52⟩
  | 483 => some ⟨false,11,36⟩
  | 484 => some ⟨true,11,36⟩
  | 485 => some ⟨false,11,20⟩
  | 486 => some ⟨true,11,20⟩
  | 487 => some ⟨false,11,4⟩
  | 488 => some ⟨true,11,4⟩
  | 489 => some ⟨false,7,120⟩
  | 490 => some ⟨true,7,120⟩
  | 491 => some ⟨false,7,104⟩
  | 492 => some ⟨true,7,104⟩
  | 493 => some ⟨false,7,88⟩
  | 494 => some ⟨true,7,88⟩
  | 495 => some ⟨false,7,72⟩
  | 496 => some ⟨true,7,72⟩
  | 497 => some ⟨false,7,56⟩
  | 498 => some ⟨true,7,56⟩
  | 499 => some ⟨false,7,40⟩
  | 500 => some ⟨true,7,40⟩
  | 501 => some ⟨false,7,24⟩
  | 502 => some ⟨true,7,24⟩
  | 503 => some ⟨false,7,8⟩
  | 504 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 52, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row268 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 105 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 105) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 52 127 112 10 96 = [94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row282 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 105 → positive (val t A B rest) [70, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 105) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 52 127 112 9 112 = [70, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row318 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 107 → positive (val t A B rest) [55, 70, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 107) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 52 125 114 9 112 = [55, 70, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row370 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 109 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 109) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 52 123 116 10 96 = [94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row384 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 109 → positive (val t A B rest) [70, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 109) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 52 123 116 9 112 = [70, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row438 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 111 → positive (val t A B rest) [55, 70, 84] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 111) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 52 121 118 9 112 = [55, 70, 84] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row710 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [105, 107, 109, 111, 113, 115, 117, 119] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 105) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 105) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 107) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 107) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 109) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 109) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 111) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 111) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 113) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 113) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 115) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 115) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 117) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 117) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 119) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 119) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row946 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 129 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 129) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 52 111 116 10 96 = [94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row947 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 130 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 130) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 10 96 = [42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1021 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 132 → positive (val t A B rest) [3, 18, 32] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 132) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 9 112 = [3, 18, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1186 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [121, 123, 125, 127, 129, 131, 133, 135] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 241634 i j = true →
      (16 : Nat).testBit i.val ≠ (16 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (16 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 121) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 121) (rev := false) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 123) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 123) (rev := false) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 125) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 125) (rev := false) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 127) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 127) (rev := false) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 129) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 129) (rev := false) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 131) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 131) (rev := false) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 133) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 133) (rev := false) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 135) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 135) (rev := false) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)

theorem row1187 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [122, 124, 126, 128, 130, 132, 134, 136] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 241634 i j = true →
      (16 : Nat).testBit i.val ≠ (16 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (16 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 122) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 122) (rev := true) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 124) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 124) (rev := true) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 126) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 126) (rev := true) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 128) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 128) (rev := true) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 130) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 130) (rev := true) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 132) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 132) (rev := true) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 134) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 134) (rev := true) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 136) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 136) (rev := true) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)

theorem row4327 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 10 96 = [42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4453 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [234, 236, 238, 240, 242, 244, 246, 248] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 234) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 236) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 238) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row10339 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 10 96 = [42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10409 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [442, 444, 446, 448, 450, 452, 454, 456] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row10411 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [3, 18, 32] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 112 9 = [3, 18, 32] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10784 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 52 15 125 10 96 = [94] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10854 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [457, 459, 461, 463, 465, 467, 469, 471] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row10855 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [458, 460, 462, 464, 466, 468, 470, 472] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row11709 (agree : Realizes G t 241634) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 96 = [42] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11770 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [489, 491, 493, 495, 497, 499, 501, 503] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row11771 (agree : Realizes G t 241634) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [490, 492, 494, 496, 498, 500, 502, 504] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 241634 i j = true →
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
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach241634
