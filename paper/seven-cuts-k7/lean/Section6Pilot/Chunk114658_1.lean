import Section6Pilot.Base114658
namespace Section6Pilot.Assemble114658
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask114658 Attach114658 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem c33319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8232 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8232.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8233 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux8233.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8233 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8233.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8234 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8234.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8234 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8234.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8235 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux8235.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8235 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8235.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8235 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8235.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8236 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8236.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8236 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8236.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8236 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8236.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8237 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux8237.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8237 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux8237.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8237 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8237.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8238 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8238.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8238 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8238.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8238 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux8238.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 51 [0, 0, 1, 0, 2, 2, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8239 → ¬ v t A B 501 → False := by
  intro p deny
  exact deny (aux501.mpr (aux8239.mp p).2)

theorem c33370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8240 → ¬ v t A B 503 → False := by
  intro p deny
  exact deny (aux503.mpr (aux8240.mp p).2)

theorem c33371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8240 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8240.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8241 → ¬ v t A B 517 → False := by
  intro p deny
  exact deny (aux517.mpr (aux8241.mp p).2)

theorem c33374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8242 → ¬ v t A B 519 → False := by
  intro p deny
  exact deny (aux519.mpr (aux8242.mp p).2)

theorem c33375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8242 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8242.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8243 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux8243.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8244 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8244.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8244 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux8244.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 51 [0, 0, 1, 0, 2, 2, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8245 → ¬ v t A B 549 → False := by
  intro p deny
  exact deny (aux549.mpr (aux8245.mp p).2)

theorem c33386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8246 → ¬ v t A B 551 → False := by
  intro p deny
  exact deny (aux551.mpr (aux8246.mp p).2)

theorem c33387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8246 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8246.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8247 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux8247.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8248 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8248.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8249 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux8249.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8249 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux8249.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8249 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8249.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8250 → ¬ v t A B 89 → False := by
  intro p deny
  have hsw := (aux8250.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 89 [0, 1, 2, 1, 3, 4, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8250 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8250.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8251 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8251.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8251 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8251.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8252 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8252.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8252 → ¬ v t A B 53 → False := by
  intro p deny
  have hsw := (aux8252.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 53 [0, 0, 1, 0, 2, 2, 3] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8252 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8252.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8253 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux8253.mp p).2)

theorem c33422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8254 → ¬ v t A B 611 → False := by
  intro p deny
  exact deny (aux611.mpr (aux8254.mp p).2)

theorem c33423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8254 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8254.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8255 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux8255.mp p).2)

theorem c33426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8256 → ¬ v t A B 623 → False := by
  intro p deny
  exact deny (aux623.mpr (aux8256.mp p).2)

theorem c33427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8256 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8256.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8257 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8257.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8258 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8258.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8258 → ¬ v t A B 53 → False := by
  intro p deny
  have hsw := (aux8258.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 53 [0, 0, 1, 0, 2, 2, 3] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8258 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux8258.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 51 [0, 0, 1, 0, 2, 2, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8259 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux8259.mp p).2)

theorem c33438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8260 → ¬ v t A B 647 → False := by
  intro p deny
  exact deny (aux647.mpr (aux8260.mp p).2)

theorem c33439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8260 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8260.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8261 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8261.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8262 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8262.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8263 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8263.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8263 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8263.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8264 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8264.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8264 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8264.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8265 → ¬ v t A B 8 → False := by
  intro p deny
  have hsw := (aux8265.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 7 8 [0, 0, 1, 2, 3, 3, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8265 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8265.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8266 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8266.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8266 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux8266.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 51 [0, 0, 1, 0, 2, 2, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8267 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux8267.mp p).2)

theorem c33465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8268 → ¬ v t A B 615 → False := by
  intro p deny
  exact deny (aux615.mpr (aux8268.mp p).2)

theorem c33466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8269 → ¬ v t A B 625 → False := by
  intro p deny
  exact deny (aux625.mpr (aux8269.mp p).2)

theorem c33467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8270 → ¬ v t A B 627 → False := by
  intro p deny
  exact deny (aux627.mpr (aux8270.mp p).2)

theorem c33468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8271 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux8271.mp p).2)

theorem c33470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8272 → ¬ v t A B 639 → False := by
  intro p deny
  exact deny (aux639.mpr (aux8272.mp p).2)

theorem c33471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8272 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux8272.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 51 [0, 0, 1, 0, 2, 2, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8273 → ¬ v t A B 649 → False := by
  intro p deny
  exact deny (aux649.mpr (aux8273.mp p).2)

theorem c33473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8274 → ¬ v t A B 651 → False := by
  intro p deny
  exact deny (aux651.mpr (aux8274.mp p).2)

theorem c33474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8275 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux8275.mp p).2)

theorem c33476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8276 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux8276.mp p).2)

theorem c33477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8276 → ¬ v t A B 58 → False := by
  intro p deny
  have hsw := (aux8276.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 7 58 [0, 0, 1, 2, 3, 3, 1] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8277 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux8277.mp p).2)

theorem c33479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8277 → ¬ v t A B 29 → False := by
  intro p deny
  have hsw := (aux8277.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 28 29 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8278 → ¬ v t A B 675 → False := by
  intro p deny
  exact deny (aux675.mpr (aux8278.mp p).2)

theorem c33481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8278 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux8278.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 28 79 [0, 1, 2, 0, 3, 3, 2] (fun i => Paired.flip pair_18 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 36 → ¬ v t A B 8223 → ¬ v t A B 8225 → ¬ v t A B 8227 → ¬ v t A B 8229 → ¬ v t A B 8231 → ¬ v t A B 8233 → ¬ v t A B 8235 → ¬ v t A B 8237 → ¬ v t A B 8239 → ¬ v t A B 8241 → ¬ v t A B 8243 → ¬ v t A B 8245 → ¬ v t A B 8247 → ¬ v t A B 8249 → ¬ v t A B 8251 → ¬ v t A B 8253 → ¬ v t A B 8255 → ¬ v t A B 8257 → ¬ v t A B 8259 → ¬ v t A B 8261 → ¬ v t A B 8263 → ¬ v t A B 8265 → ¬ v t A B 8267 → ¬ v t A B 8269 → ¬ v t A B 8271 → ¬ v t A B 8273 → ¬ v t A B 8275 → ¬ v t A B 8277 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 8223), (24, 8225), (17, 8227), (16, 8229), (9, 8231), (8, 8233), (1, 8235), (131072, 8237), (131096, 8239), (131089, 8241), (131088, 8243), (131081, 8245), (131080, 8247), (131073, 8249), (16384, 8251), (16408, 8253), (16401, 8255), (16400, 8257), (16393, 8259), (16392, 8261), (16385, 8263), (147456, 8265), (147480, 8267), (147473, 8269), (147472, 8271), (147465, 8273), (147464, 8275), (147457, 8277)]
    (RawFast.sound_cons (P := P) aux8223.mpr (RawFast.sound_cons (P := P) aux8225.mpr (RawFast.sound_cons (P := P) aux8227.mpr (RawFast.sound_cons (P := P) aux8229.mpr (RawFast.sound_cons (P := P) aux8231.mpr (RawFast.sound_cons (P := P) aux8233.mpr (RawFast.sound_cons (P := P) aux8235.mpr (RawFast.sound_cons (P := P) aux8237.mpr (RawFast.sound_cons (P := P) aux8239.mpr (RawFast.sound_cons (P := P) aux8241.mpr (RawFast.sound_cons (P := P) aux8243.mpr (RawFast.sound_cons (P := P) aux8245.mpr (RawFast.sound_cons (P := P) aux8247.mpr (RawFast.sound_cons (P := P) aux8249.mpr (RawFast.sound_cons (P := P) aux8251.mpr (RawFast.sound_cons (P := P) aux8253.mpr (RawFast.sound_cons (P := P) aux8255.mpr (RawFast.sound_cons (P := P) aux8257.mpr (RawFast.sound_cons (P := P) aux8259.mpr (RawFast.sound_cons (P := P) aux8261.mpr (RawFast.sound_cons (P := P) aux8263.mpr (RawFast.sound_cons (P := P) aux8265.mpr (RawFast.sound_cons (P := P) aux8267.mpr (RawFast.sound_cons (P := P) aux8269.mpr (RawFast.sound_cons (P := P) aux8271.mpr (RawFast.sound_cons (P := P) aux8273.mpr (RawFast.sound_cons (P := P) aux8275.mpr (RawFast.sound_cons (P := P) aux8277.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [8223, 8225, 8227, 8229, 8231, 8233, 8235, 8237, 8239, 8241, 8243, 8245, 8247, 8249, 8251, 8253, 8255, 8257, 8259, 8261, 8263, 8265, 8267, 8269, 8271, 8273, 8275, 8277] (by decide +kernel)

theorem c33483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 86 → ¬ v t A B 8224 → ¬ v t A B 8226 → ¬ v t A B 8228 → ¬ v t A B 8230 → ¬ v t A B 8232 → ¬ v t A B 8234 → ¬ v t A B 8236 → ¬ v t A B 8238 → ¬ v t A B 8240 → ¬ v t A B 8242 → ¬ v t A B 8244 → ¬ v t A B 8246 → ¬ v t A B 8248 → ¬ v t A B 8250 → ¬ v t A B 8252 → ¬ v t A B 8254 → ¬ v t A B 8256 → ¬ v t A B 8258 → ¬ v t A B 8260 → ¬ v t A B 8262 → ¬ v t A B 8264 → ¬ v t A B 8266 → ¬ v t A B 8268 → ¬ v t A B 8270 → ¬ v t A B 8272 → ¬ v t A B 8274 → ¬ v t A B 8276 → ¬ v t A B 8278 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 35 86 [0, 1, 2, 1, 3, 3, 2] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 8224), (24, 8226), (17, 8228), (16, 8230), (9, 8232), (8, 8234), (1, 8236), (131072, 8238), (131096, 8240), (131089, 8242), (131088, 8244), (131081, 8246), (131080, 8248), (131073, 8250), (16384, 8252), (16408, 8254), (16401, 8256), (16400, 8258), (16393, 8260), (16392, 8262), (16385, 8264), (147456, 8266), (147480, 8268), (147473, 8270), (147472, 8272), (147465, 8274), (147464, 8276), (147457, 8278)]
    (RawFast.sound_cons (P := P) aux8224.mpr (RawFast.sound_cons (P := P) aux8226.mpr (RawFast.sound_cons (P := P) aux8228.mpr (RawFast.sound_cons (P := P) aux8230.mpr (RawFast.sound_cons (P := P) aux8232.mpr (RawFast.sound_cons (P := P) aux8234.mpr (RawFast.sound_cons (P := P) aux8236.mpr (RawFast.sound_cons (P := P) aux8238.mpr (RawFast.sound_cons (P := P) aux8240.mpr (RawFast.sound_cons (P := P) aux8242.mpr (RawFast.sound_cons (P := P) aux8244.mpr (RawFast.sound_cons (P := P) aux8246.mpr (RawFast.sound_cons (P := P) aux8248.mpr (RawFast.sound_cons (P := P) aux8250.mpr (RawFast.sound_cons (P := P) aux8252.mpr (RawFast.sound_cons (P := P) aux8254.mpr (RawFast.sound_cons (P := P) aux8256.mpr (RawFast.sound_cons (P := P) aux8258.mpr (RawFast.sound_cons (P := P) aux8260.mpr (RawFast.sound_cons (P := P) aux8262.mpr (RawFast.sound_cons (P := P) aux8264.mpr (RawFast.sound_cons (P := P) aux8266.mpr (RawFast.sound_cons (P := P) aux8268.mpr (RawFast.sound_cons (P := P) aux8270.mpr (RawFast.sound_cons (P := P) aux8272.mpr (RawFast.sound_cons (P := P) aux8274.mpr (RawFast.sound_cons (P := P) aux8276.mpr (RawFast.sound_cons (P := P) aux8278.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [8224, 8226, 8228, 8230, 8232, 8234, 8236, 8238, 8240, 8242, 8244, 8246, 8248, 8250, 8252, 8254, 8256, 8258, 8260, 8262, 8264, 8266, 8268, 8270, 8272, 8274, 8276, 8278] (by decide +kernel)

theorem c33670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8361 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8361.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8363 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8363.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8365 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8365.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8367 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux8367.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8369 → ¬ v t A B 749 → False := by
  intro p deny
  exact deny (aux749.mpr (aux8369.mp p).2)

theorem c33704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8371 → ¬ v t A B 753 → False := by
  intro p deny
  exact deny (aux753.mpr (aux8371.mp p).2)

theorem c33707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8373 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux8373.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8375 → ¬ v t A B 765 → False := by
  intro p deny
  exact deny (aux765.mpr (aux8375.mp p).2)

theorem c33712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8377 → ¬ v t A B 769 → False := by
  intro p deny
  exact deny (aux769.mpr (aux8377.mp p).2)

theorem c33716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8379 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux8379.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8379 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux8379.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8381 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux8381.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8383 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux8383.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8385 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux8385.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8387 → ¬ v t A B 791 → False := by
  intro p deny
  exact deny (aux791.mpr (aux8387.mp p).2)

theorem c33736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8389 → ¬ v t A B 795 → False := by
  intro p deny
  exact deny (aux795.mpr (aux8389.mp p).2)

theorem c33741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8391 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux8391.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8393 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux8393.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8395 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux8395.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8397 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8397.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8399 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8399.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8401 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8401.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c33770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 37 → ¬ v t A B 8361 → ¬ v t A B 8363 → ¬ v t A B 8365 → ¬ v t A B 8367 → ¬ v t A B 8369 → ¬ v t A B 8371 → ¬ v t A B 8373 → ¬ v t A B 8375 → ¬ v t A B 8377 → ¬ v t A B 8379 → ¬ v t A B 8381 → ¬ v t A B 8383 → ¬ v t A B 8385 → ¬ v t A B 8387 → ¬ v t A B 8389 → ¬ v t A B 8391 → ¬ v t A B 8393 → ¬ v t A B 8395 → ¬ v t A B 8397 → ¬ v t A B 8399 → ¬ v t A B 8401 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 1, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 8361), (16, 8363), (4, 8365), (1572864, 8367), (1572880, 8369), (1572868, 8371), (1064960, 8373), (1064976, 8375), (1064964, 8377), (1048576, 8379), (1048592, 8381), (1048580, 8383), (540672, 8385), (540688, 8387), (540676, 8389), (524288, 8391), (524304, 8393), (524292, 8395), (16384, 8397), (16400, 8399), (16388, 8401)]
    (RawFast.sound_cons (P := P) aux8361.mpr (RawFast.sound_cons (P := P) aux8363.mpr (RawFast.sound_cons (P := P) aux8365.mpr (RawFast.sound_cons (P := P) aux8367.mpr (RawFast.sound_cons (P := P) aux8369.mpr (RawFast.sound_cons (P := P) aux8371.mpr (RawFast.sound_cons (P := P) aux8373.mpr (RawFast.sound_cons (P := P) aux8375.mpr (RawFast.sound_cons (P := P) aux8377.mpr (RawFast.sound_cons (P := P) aux8379.mpr (RawFast.sound_cons (P := P) aux8381.mpr (RawFast.sound_cons (P := P) aux8383.mpr (RawFast.sound_cons (P := P) aux8385.mpr (RawFast.sound_cons (P := P) aux8387.mpr (RawFast.sound_cons (P := P) aux8389.mpr (RawFast.sound_cons (P := P) aux8391.mpr (RawFast.sound_cons (P := P) aux8393.mpr (RawFast.sound_cons (P := P) aux8395.mpr (RawFast.sound_cons (P := P) aux8397.mpr (RawFast.sound_cons (P := P) aux8399.mpr (RawFast.sound_cons (P := P) aux8401.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))
    [8361, 8363, 8365, 8367, 8369, 8371, 8373, 8375, 8377, 8379, 8381, 8383, 8385, 8387, 8389, 8391, 8393, 8395, 8397, 8399, 8401] (by decide +kernel)

theorem c34124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8505 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8505.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8505 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8505.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8506 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8506.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8506 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8506.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8507 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8507.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8508 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8508.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8509 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8509.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8510 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8510.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8511 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8511.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8512 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8512.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8513 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8513.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8514 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8514.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8515 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8515.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8516 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8516.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8517 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux8517.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8517 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8517.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8518 → ¬ v t A B 95 → False := by
  intro p deny
  have hsw := (aux8518.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 95 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8518 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8518.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8519 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8519.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8520 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8520.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8520 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux8520.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8521 → ¬ v t A B 749 → False := by
  intro p deny
  exact deny (aux749.mpr (aux8521.mp p).2)

theorem c34181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8522 → ¬ v t A B 751 → False := by
  intro p deny
  exact deny (aux751.mpr (aux8522.mp p).2)

theorem c34182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8523 → ¬ v t A B 765 → False := by
  intro p deny
  exact deny (aux765.mpr (aux8523.mp p).2)

theorem c34183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8524 → ¬ v t A B 767 → False := by
  intro p deny
  exact deny (aux767.mpr (aux8524.mp p).2)

theorem c34184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8525 → ¬ v t A B 525 → False := by
  intro p deny
  exact deny (aux525.mpr (aux8525.mp p).2)

theorem c34185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8525 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux8525.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8526 → ¬ v t A B 527 → False := by
  intro p deny
  exact deny (aux527.mpr (aux8526.mp p).2)

theorem c34187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8526 → ¬ v t A B 91 → False := by
  intro p deny
  have hsw := (aux8526.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 91 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8527 → ¬ v t A B 791 → False := by
  intro p deny
  exact deny (aux791.mpr (aux8527.mp p).2)

theorem c34189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8528 → ¬ v t A B 793 → False := by
  intro p deny
  exact deny (aux793.mpr (aux8528.mp p).2)

theorem c34190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8529 → ¬ v t A B 529 → False := by
  intro p deny
  exact deny (aux529.mpr (aux8529.mp p).2)

theorem c34191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8529 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux8529.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 8530 → ¬ v t A B 531 → False := by
  intro p deny
  exact deny (aux531.mpr (aux8530.mp p).2)

theorem c34193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8530 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux8530.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8531 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux8531.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 8532 → ¬ v t A B 88 → False := by
  intro p deny
  have hsw := (aux8532.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 37 88 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c34198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 37 → ¬ v t A B 8505 → ¬ v t A B 8507 → ¬ v t A B 8509 → ¬ v t A B 8511 → ¬ v t A B 8513 → ¬ v t A B 8515 → ¬ v t A B 8517 → ¬ v t A B 8519 → ¬ v t A B 8521 → ¬ v t A B 8523 → ¬ v t A B 8525 → ¬ v t A B 8527 → ¬ v t A B 8529 → ¬ v t A B 8531 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 1, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 8505), (1572864, 8507), (1064960, 8509), (1048576, 8511), (540672, 8513), (524288, 8515), (16384, 8517), (16, 8519), (1572880, 8521), (1064976, 8523), (1048592, 8525), (540688, 8527), (524304, 8529), (16400, 8531)]
    (RawFast.sound_cons (P := P) aux8505.mpr (RawFast.sound_cons (P := P) aux8507.mpr (RawFast.sound_cons (P := P) aux8509.mpr (RawFast.sound_cons (P := P) aux8511.mpr (RawFast.sound_cons (P := P) aux8513.mpr (RawFast.sound_cons (P := P) aux8515.mpr (RawFast.sound_cons (P := P) aux8517.mpr (RawFast.sound_cons (P := P) aux8519.mpr (RawFast.sound_cons (P := P) aux8521.mpr (RawFast.sound_cons (P := P) aux8523.mpr (RawFast.sound_cons (P := P) aux8525.mpr (RawFast.sound_cons (P := P) aux8527.mpr (RawFast.sound_cons (P := P) aux8529.mpr (RawFast.sound_cons (P := P) aux8531.mpr (RawFast.sound_nil (P := P))))))))))))))))
    [8505, 8507, 8509, 8511, 8513, 8515, 8517, 8519, 8521, 8523, 8525, 8527, 8529, 8531] (by decide +kernel)

theorem c34199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 87 → ¬ v t A B 8506 → ¬ v t A B 8508 → ¬ v t A B 8510 → ¬ v t A B 8512 → ¬ v t A B 8514 → ¬ v t A B 8516 → ¬ v t A B 8518 → ¬ v t A B 8520 → ¬ v t A B 8522 → ¬ v t A B 8524 → ¬ v t A B 8526 → ¬ v t A B 8528 → ¬ v t A B 8530 → ¬ v t A B 8532 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 36 87 [0, 1, 2, 1, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 8506), (1572864, 8508), (1064960, 8510), (1048576, 8512), (540672, 8514), (524288, 8516), (16384, 8518), (16, 8520), (1572880, 8522), (1064976, 8524), (1048592, 8526), (540688, 8528), (524304, 8530), (16400, 8532)]
    (RawFast.sound_cons (P := P) aux8506.mpr (RawFast.sound_cons (P := P) aux8508.mpr (RawFast.sound_cons (P := P) aux8510.mpr (RawFast.sound_cons (P := P) aux8512.mpr (RawFast.sound_cons (P := P) aux8514.mpr (RawFast.sound_cons (P := P) aux8516.mpr (RawFast.sound_cons (P := P) aux8518.mpr (RawFast.sound_cons (P := P) aux8520.mpr (RawFast.sound_cons (P := P) aux8522.mpr (RawFast.sound_cons (P := P) aux8524.mpr (RawFast.sound_cons (P := P) aux8526.mpr (RawFast.sound_cons (P := P) aux8528.mpr (RawFast.sound_cons (P := P) aux8530.mpr (RawFast.sound_cons (P := P) aux8532.mpr (RawFast.sound_nil (P := P))))))))))))))))
    [8506, 8508, 8510, 8512, 8514, 8516, 8518, 8520, 8522, 8524, 8526, 8528, 8530, 8532] (by decide +kernel)

theorem c35501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9005 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux9005.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9005 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9005.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9005 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9005.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9007 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux9007.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9007 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9007.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9009 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9009.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9011 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux9011.mp p).2)

theorem c35557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9013 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9013.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9015 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux9015.mp p).2)

theorem c35569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9017 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux9017.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9017 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9017.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9019 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux9019.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 0, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9021 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9021.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9023 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux9023.mp p).2)

theorem c35607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9025 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9025.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9027 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux9027.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 4, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9029 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9029.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9031 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9031.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9033 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9033.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9035 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9035.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9037 → ¬ v t A B 501 → False := by
  intro p deny
  exact deny (aux501.mpr (aux9037.mp p).2)

theorem c35675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9037 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9037.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9039 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux9039.mp p).2)

theorem c35680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9041 → ¬ v t A B 517 → False := by
  intro p deny
  exact deny (aux517.mpr (aux9041.mp p).2)

theorem c35681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9041 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9041.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9043 → ¬ v t A B 625 → False := by
  intro p deny
  exact deny (aux625.mpr (aux9043.mp p).2)

theorem c35687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9045 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9045.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9047 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux9047.mp p).2)

theorem c35698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9049 → ¬ v t A B 549 → False := by
  intro p deny
  exact deny (aux549.mpr (aux9049.mp p).2)

theorem c35699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9049 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9049.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9051 → ¬ v t A B 649 → False := by
  intro p deny
  exact deny (aux649.mpr (aux9051.mp p).2)

theorem c35705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9053 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux9053.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9055 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux9055.mp p).2)

theorem c35718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9057 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9057.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9059 → ¬ v t A B 32 → False := by
  intro p deny
  have hsw := (aux9059.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 39 → ¬ v t A B 9005 → ¬ v t A B 9007 → ¬ v t A B 9009 → ¬ v t A B 9011 → ¬ v t A B 9013 → ¬ v t A B 9015 → ¬ v t A B 9017 → ¬ v t A B 9019 → ¬ v t A B 9021 → ¬ v t A B 9023 → ¬ v t A B 9025 → ¬ v t A B 9027 → ¬ v t A B 9029 → ¬ v t A B 9031 → ¬ v t A B 9033 → ¬ v t A B 9035 → ¬ v t A B 9037 → ¬ v t A B 9039 → ¬ v t A B 9041 → ¬ v t A B 9043 → ¬ v t A B 9045 → ¬ v t A B 9047 → ¬ v t A B 9049 → ¬ v t A B 9051 → ¬ v t A B 9053 → ¬ v t A B 9055 → ¬ v t A B 9057 → ¬ v t A B 9059 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 1, 3, 4, 2] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 4, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 9005), (16384, 9007), (24, 9009), (16408, 9011), (17, 9013), (16401, 9015), (16, 9017), (16400, 9019), (9, 9021), (16393, 9023), (8, 9025), (16392, 9027), (1, 9029), (16385, 9031), (131072, 9033), (147456, 9035), (131096, 9037), (147480, 9039), (131089, 9041), (147473, 9043), (131088, 9045), (147472, 9047), (131081, 9049), (147465, 9051), (131080, 9053), (147464, 9055), (131073, 9057), (147457, 9059)]
    (RawFast.sound_cons (P := P) aux9005.mpr (RawFast.sound_cons (P := P) aux9007.mpr (RawFast.sound_cons (P := P) aux9009.mpr (RawFast.sound_cons (P := P) aux9011.mpr (RawFast.sound_cons (P := P) aux9013.mpr (RawFast.sound_cons (P := P) aux9015.mpr (RawFast.sound_cons (P := P) aux9017.mpr (RawFast.sound_cons (P := P) aux9019.mpr (RawFast.sound_cons (P := P) aux9021.mpr (RawFast.sound_cons (P := P) aux9023.mpr (RawFast.sound_cons (P := P) aux9025.mpr (RawFast.sound_cons (P := P) aux9027.mpr (RawFast.sound_cons (P := P) aux9029.mpr (RawFast.sound_cons (P := P) aux9031.mpr (RawFast.sound_cons (P := P) aux9033.mpr (RawFast.sound_cons (P := P) aux9035.mpr (RawFast.sound_cons (P := P) aux9037.mpr (RawFast.sound_cons (P := P) aux9039.mpr (RawFast.sound_cons (P := P) aux9041.mpr (RawFast.sound_cons (P := P) aux9043.mpr (RawFast.sound_cons (P := P) aux9045.mpr (RawFast.sound_cons (P := P) aux9047.mpr (RawFast.sound_cons (P := P) aux9049.mpr (RawFast.sound_cons (P := P) aux9051.mpr (RawFast.sound_cons (P := P) aux9053.mpr (RawFast.sound_cons (P := P) aux9055.mpr (RawFast.sound_cons (P := P) aux9057.mpr (RawFast.sound_cons (P := P) aux9059.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [9005, 9007, 9009, 9011, 9013, 9015, 9017, 9019, 9021, 9023, 9025, 9027, 9029, 9031, 9033, 9035, 9037, 9039, 9041, 9043, 9045, 9047, 9049, 9051, 9053, 9055, 9057, 9059] (by decide +kernel)

theorem c35872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9119 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9119.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9119 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9119.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9121 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9121.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9121 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9121.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9123 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9123.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9123 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9123.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9125 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9125.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9125 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9125.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9127 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9127.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9127 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9127.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9129 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9129.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9129 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9129.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9131 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9131.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9131 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9131.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9133 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9133.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9133 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9133.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9135 → ¬ v t A B 839 → False := by
  intro p deny
  exact deny (aux839.mpr (aux9135.mp p).2)

theorem c35980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9137 → ¬ v t A B 843 → False := by
  intro p deny
  exact deny (aux843.mpr (aux9137.mp p).2)

theorem c35982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9139 → ¬ v t A B 493 → False := by
  intro p deny
  exact deny (aux493.mpr (aux9139.mp p).2)

theorem c35983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9139 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9139.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9141 → ¬ v t A B 849 → False := by
  intro p deny
  exact deny (aux849.mpr (aux9141.mp p).2)

theorem c35988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9143 → ¬ v t A B 497 → False := by
  intro p deny
  exact deny (aux497.mpr (aux9143.mp p).2)

theorem c35989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9143 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux9143.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9145 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux9145.mp p).2)

theorem c35993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9145 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9145.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9147 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9147.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c35998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9147 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9147.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9149 → ¬ v t A B 859 → False := by
  intro p deny
  exact deny (aux859.mpr (aux9149.mp p).2)

theorem c36006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9151 → ¬ v t A B 863 → False := by
  intro p deny
  exact deny (aux863.mpr (aux9151.mp p).2)

theorem c36008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9153 → ¬ v t A B 509 → False := by
  intro p deny
  exact deny (aux509.mpr (aux9153.mp p).2)

theorem c36009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9153 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9153.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9155 → ¬ v t A B 869 → False := by
  intro p deny
  exact deny (aux869.mpr (aux9155.mp p).2)

theorem c36014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9157 → ¬ v t A B 513 → False := by
  intro p deny
  exact deny (aux513.mpr (aux9157.mp p).2)

theorem c36015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9157 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux9157.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9159 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux9159.mp p).2)

theorem c36019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9159 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9159.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9161 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux9161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 2, 2, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9161 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux9161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 2, 2, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9163 → ¬ v t A B 749 → False := by
  intro p deny
  exact deny (aux749.mpr (aux9163.mp p).2)

theorem c36039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9163 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux9163.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 3, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9165 → ¬ v t A B 765 → False := by
  intro p deny
  exact deny (aux765.mpr (aux9165.mp p).2)

theorem c36043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9165 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux9165.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 3, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9167 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux9167.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 2, 2, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9167 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux9167.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 3, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9169 → ¬ v t A B 791 → False := by
  intro p deny
  exact deny (aux791.mpr (aux9169.mp p).2)

theorem c36055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9169 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux9169.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 3, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9171 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux9171.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 2, 2, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9173 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9173 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux9173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 0, 2, 3, 2] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9175 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9175.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9175 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9175.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9177 → ¬ v t A B 893 → False := by
  intro p deny
  exact deny (aux893.mpr (aux9177.mp p).2)

theorem c36084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9179 → ¬ v t A B 897 → False := by
  intro p deny
  exact deny (aux897.mpr (aux9179.mp p).2)

theorem c36086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9181 → ¬ v t A B 541 → False := by
  intro p deny
  exact deny (aux541.mpr (aux9181.mp p).2)

theorem c36087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9181 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9181.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9183 → ¬ v t A B 903 → False := by
  intro p deny
  exact deny (aux903.mpr (aux9183.mp p).2)

theorem c36092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9185 → ¬ v t A B 545 → False := by
  intro p deny
  exact deny (aux545.mpr (aux9185.mp p).2)

theorem c36093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9185 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux9185.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9187 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux9187.mp p).2)

theorem c36097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9187 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux9187.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9189 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9191 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9191.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9193 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9193.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9195 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9195.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9197 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9197.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9199 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9199.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9201 → ¬ v t A B 14 → False := by
  intro p deny
  have hsw := (aux9201.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 13 14 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9203 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9203.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9203 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux9203.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9205 → ¬ v t A B 757 → False := by
  intro p deny
  exact deny (aux757.mpr (aux9205.mp p).2)

theorem c36169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9205 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9205.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9207 → ¬ v t A B 773 → False := by
  intro p deny
  exact deny (aux773.mpr (aux9207.mp p).2)

theorem c36173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9207 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9207.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9209 → ¬ v t A B 573 → False := by
  intro p deny
  exact deny (aux573.mpr (aux9209.mp p).2)

theorem c36177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9209 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9209.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9209 → ¬ v t A B 31 → False := by
  intro p deny
  have hsw := (aux9209.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 30 31 [0, 1, 2, 0, 3, 3, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9209 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9209.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9211 → ¬ v t A B 799 → False := by
  intro p deny
  exact deny (aux799.mpr (aux9211.mp p).2)

theorem c36185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9211 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9211.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9213 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9213.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9213 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux9213.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9215 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9215.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9215 → ¬ v t A B 33 → False := by
  intro p deny
  have hsw := (aux9215.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 32 33 [0, 1, 2, 0, 3, 4, 3] (fun i => Paired.flip pair_21 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 40 → ¬ v t A B 9119 → ¬ v t A B 9121 → ¬ v t A B 9123 → ¬ v t A B 9125 → ¬ v t A B 9127 → ¬ v t A B 9129 → ¬ v t A B 9131 → ¬ v t A B 9133 → ¬ v t A B 9135 → ¬ v t A B 9137 → ¬ v t A B 9139 → ¬ v t A B 9141 → ¬ v t A B 9143 → ¬ v t A B 9145 → ¬ v t A B 9147 → ¬ v t A B 9149 → ¬ v t A B 9151 → ¬ v t A B 9153 → ¬ v t A B 9155 → ¬ v t A B 9157 → ¬ v t A B 9159 → ¬ v t A B 9161 → ¬ v t A B 9163 → ¬ v t A B 9165 → ¬ v t A B 9167 → ¬ v t A B 9169 → ¬ v t A B 9171 → ¬ v t A B 9173 → ¬ v t A B 9175 → ¬ v t A B 9177 → ¬ v t A B 9179 → ¬ v t A B 9181 → ¬ v t A B 9183 → ¬ v t A B 9185 → ¬ v t A B 9187 → ¬ v t A B 9189 → ¬ v t A B 9191 → ¬ v t A B 9193 → ¬ v t A B 9195 → ¬ v t A B 9197 → ¬ v t A B 9199 → ¬ v t A B 9201 → ¬ v t A B 9203 → ¬ v t A B 9205 → ¬ v t A B 9207 → ¬ v t A B 9209 → ¬ v t A B 9211 → ¬ v t A B 9213 → ¬ v t A B 9215 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 4, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 9119), (1572864, 9121), (1064960, 9123), (1048576, 9125), (540672, 9127), (524288, 9129), (16384, 9131), (24, 9133), (1572888, 9135), (1064984, 9137), (1048600, 9139), (540696, 9141), (524312, 9143), (16408, 9145), (17, 9147), (1572881, 9149), (1064977, 9151), (1048593, 9153), (540689, 9155), (524305, 9157), (16401, 9159), (16, 9161), (1572880, 9163), (1064976, 9165), (1048592, 9167), (540688, 9169), (524304, 9171), (16400, 9173), (9, 9175), (1572873, 9177), (1064969, 9179), (1048585, 9181), (540681, 9183), (524297, 9185), (16393, 9187), (8, 9189), (1572872, 9191), (1064968, 9193), (1048584, 9195), (540680, 9197), (524296, 9199), (16392, 9201), (1, 9203), (1572865, 9205), (1064961, 9207), (1048577, 9209), (540673, 9211), (524289, 9213), (16385, 9215)]
    (RawFast.sound_cons (P := P) aux9119.mpr (RawFast.sound_cons (P := P) aux9121.mpr (RawFast.sound_cons (P := P) aux9123.mpr (RawFast.sound_cons (P := P) aux9125.mpr (RawFast.sound_cons (P := P) aux9127.mpr (RawFast.sound_cons (P := P) aux9129.mpr (RawFast.sound_cons (P := P) aux9131.mpr (RawFast.sound_cons (P := P) aux9133.mpr (RawFast.sound_cons (P := P) aux9135.mpr (RawFast.sound_cons (P := P) aux9137.mpr (RawFast.sound_cons (P := P) aux9139.mpr (RawFast.sound_cons (P := P) aux9141.mpr (RawFast.sound_cons (P := P) aux9143.mpr (RawFast.sound_cons (P := P) aux9145.mpr (RawFast.sound_cons (P := P) aux9147.mpr (RawFast.sound_cons (P := P) aux9149.mpr (RawFast.sound_cons (P := P) aux9151.mpr (RawFast.sound_cons (P := P) aux9153.mpr (RawFast.sound_cons (P := P) aux9155.mpr (RawFast.sound_cons (P := P) aux9157.mpr (RawFast.sound_cons (P := P) aux9159.mpr (RawFast.sound_cons (P := P) aux9161.mpr (RawFast.sound_cons (P := P) aux9163.mpr (RawFast.sound_cons (P := P) aux9165.mpr (RawFast.sound_cons (P := P) aux9167.mpr (RawFast.sound_cons (P := P) aux9169.mpr (RawFast.sound_cons (P := P) aux9171.mpr (RawFast.sound_cons (P := P) aux9173.mpr (RawFast.sound_cons (P := P) aux9175.mpr (RawFast.sound_cons (P := P) aux9177.mpr (RawFast.sound_cons (P := P) aux9179.mpr (RawFast.sound_cons (P := P) aux9181.mpr (RawFast.sound_cons (P := P) aux9183.mpr (RawFast.sound_cons (P := P) aux9185.mpr (RawFast.sound_cons (P := P) aux9187.mpr (RawFast.sound_cons (P := P) aux9189.mpr (RawFast.sound_cons (P := P) aux9191.mpr (RawFast.sound_cons (P := P) aux9193.mpr (RawFast.sound_cons (P := P) aux9195.mpr (RawFast.sound_cons (P := P) aux9197.mpr (RawFast.sound_cons (P := P) aux9199.mpr (RawFast.sound_cons (P := P) aux9201.mpr (RawFast.sound_cons (P := P) aux9203.mpr (RawFast.sound_cons (P := P) aux9205.mpr (RawFast.sound_cons (P := P) aux9207.mpr (RawFast.sound_cons (P := P) aux9209.mpr (RawFast.sound_cons (P := P) aux9211.mpr (RawFast.sound_cons (P := P) aux9213.mpr (RawFast.sound_cons (P := P) aux9215.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [9119, 9121, 9123, 9125, 9127, 9129, 9131, 9133, 9135, 9137, 9139, 9141, 9143, 9145, 9147, 9149, 9151, 9153, 9155, 9157, 9159, 9161, 9163, 9165, 9167, 9169, 9171, 9173, 9175, 9177, 9179, 9181, 9183, 9185, 9187, 9189, 9191, 9193, 9195, 9197, 9199, 9201, 9203, 9205, 9207, 9209, 9211, 9213, 9215] (by decide +kernel)

theorem c36684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9409 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9409.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9410 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9410.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9411 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9411.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9412 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9412.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9413 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9413.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9414 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9414.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9415 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux9415.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 0, 1, 0, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9416 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9416.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9417 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9417.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9418 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9418.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9419 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9419.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9420 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9420.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9421 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9421.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9421 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9421.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9422 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9422.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9423 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9423.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9424 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9424.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9425 → ¬ v t A B 839 → False := by
  intro p deny
  exact deny (aux839.mpr (aux9425.mp p).2)

theorem c36795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9426 → ¬ v t A B 841 → False := by
  intro p deny
  exact deny (aux841.mpr (aux9426.mp p).2)

theorem c36796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9427 → ¬ v t A B 843 → False := by
  intro p deny
  exact deny (aux843.mpr (aux9427.mp p).2)

theorem c36797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9428 → ¬ v t A B 845 → False := by
  intro p deny
  exact deny (aux845.mpr (aux9428.mp p).2)

theorem c36798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9429 → ¬ v t A B 493 → False := by
  intro p deny
  exact deny (aux493.mpr (aux9429.mp p).2)

theorem c36800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9430 → ¬ v t A B 495 → False := by
  intro p deny
  exact deny (aux495.mpr (aux9430.mp p).2)

theorem c36802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9431 → ¬ v t A B 849 → False := by
  intro p deny
  exact deny (aux849.mpr (aux9431.mp p).2)

theorem c36803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9432 → ¬ v t A B 851 → False := by
  intro p deny
  exact deny (aux851.mpr (aux9432.mp p).2)

theorem c36805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9433 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9433.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9434 → ¬ v t A B 499 → False := by
  intro p deny
  exact deny (aux499.mpr (aux9434.mp p).2)

theorem c36809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9435 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9435.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9436 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9436.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9437 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9437.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9438 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9438.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9439 → ¬ v t A B 859 → False := by
  intro p deny
  exact deny (aux859.mpr (aux9439.mp p).2)

theorem c36821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9440 → ¬ v t A B 861 → False := by
  intro p deny
  exact deny (aux861.mpr (aux9440.mp p).2)

theorem c36822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9441 → ¬ v t A B 863 → False := by
  intro p deny
  exact deny (aux863.mpr (aux9441.mp p).2)

theorem c36823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9442 → ¬ v t A B 865 → False := by
  intro p deny
  exact deny (aux865.mpr (aux9442.mp p).2)

theorem c36824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9443 → ¬ v t A B 509 → False := by
  intro p deny
  exact deny (aux509.mpr (aux9443.mp p).2)

theorem c36826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9444 → ¬ v t A B 511 → False := by
  intro p deny
  exact deny (aux511.mpr (aux9444.mp p).2)

theorem c36828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9445 → ¬ v t A B 869 → False := by
  intro p deny
  exact deny (aux869.mpr (aux9445.mp p).2)

theorem c36829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9446 → ¬ v t A B 871 → False := by
  intro p deny
  exact deny (aux871.mpr (aux9446.mp p).2)

theorem c36831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9447 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9447.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9448 → ¬ v t A B 515 → False := by
  intro p deny
  exact deny (aux515.mpr (aux9448.mp p).2)

theorem c36835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9449 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9449.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9450 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9450.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9451 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9451.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9452 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9452.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9453 → ¬ v t A B 749 → False := by
  intro p deny
  exact deny (aux749.mpr (aux9453.mp p).2)

theorem c36856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9454 → ¬ v t A B 751 → False := by
  intro p deny
  exact deny (aux751.mpr (aux9454.mp p).2)

theorem c36858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9455 → ¬ v t A B 765 → False := by
  intro p deny
  exact deny (aux765.mpr (aux9455.mp p).2)

theorem c36860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9456 → ¬ v t A B 767 → False := by
  intro p deny
  exact deny (aux767.mpr (aux9456.mp p).2)

theorem c36862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9457 → ¬ v t A B 525 → False := by
  intro p deny
  exact deny (aux525.mpr (aux9457.mp p).2)

theorem c36869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9458 → ¬ v t A B 52 → False := by
  intro p deny
  have hsw := (aux9458.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 1 52 [0, 0, 1, 0, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9459 → ¬ v t A B 791 → False := by
  intro p deny
  exact deny (aux791.mpr (aux9459.mp p).2)

theorem c36872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9460 → ¬ v t A B 793 → False := by
  intro p deny
  exact deny (aux793.mpr (aux9460.mp p).2)

theorem c36875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9461 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9461.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9462 → ¬ v t A B 53 → False := by
  intro p deny
  have hsw := (aux9462.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 53 [0, 0, 1, 0, 2, 2, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9463 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9463.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9464 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9464.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9465 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9465.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9466 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9466.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9467 → ¬ v t A B 893 → False := by
  intro p deny
  exact deny (aux893.mpr (aux9467.mp p).2)

theorem c36899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9468 → ¬ v t A B 895 → False := by
  intro p deny
  exact deny (aux895.mpr (aux9468.mp p).2)

theorem c36900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9469 → ¬ v t A B 897 → False := by
  intro p deny
  exact deny (aux897.mpr (aux9469.mp p).2)

theorem c36901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9470 → ¬ v t A B 899 → False := by
  intro p deny
  exact deny (aux899.mpr (aux9470.mp p).2)

theorem c36902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9471 → ¬ v t A B 541 → False := by
  intro p deny
  exact deny (aux541.mpr (aux9471.mp p).2)

theorem c36904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9472 → ¬ v t A B 543 → False := by
  intro p deny
  exact deny (aux543.mpr (aux9472.mp p).2)

theorem c36906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9473 → ¬ v t A B 903 → False := by
  intro p deny
  exact deny (aux903.mpr (aux9473.mp p).2)

theorem c36907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9474 → ¬ v t A B 905 → False := by
  intro p deny
  exact deny (aux905.mpr (aux9474.mp p).2)

theorem c36909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9475 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9475.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9476 → ¬ v t A B 547 → False := by
  intro p deny
  exact deny (aux547.mpr (aux9476.mp p).2)

theorem c36913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9477 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9477.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9478 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9478.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9479 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9479.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9480 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9480.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9481 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux9481.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9482 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9482.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9483 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux9483.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9484 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9484.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9485 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux9485.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9486 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9486.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9487 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux9487.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9488 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9488.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9489 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9489.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9490 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9490.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9491 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9491.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9491 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux9491.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9492 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux9492.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 65 [0, 0, 1, 2, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9493 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9493.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9494 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9494.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9495 → ¬ v t A B 757 → False := by
  intro p deny
  exact deny (aux757.mpr (aux9495.mp p).2)

theorem c36986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9496 → ¬ v t A B 759 → False := by
  intro p deny
  exact deny (aux759.mpr (aux9496.mp p).2)

theorem c36989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9497 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9497.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9498 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux9498.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 84 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9499 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux9499.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c36998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9500 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux9500.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 84 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9501 → ¬ v t A B 799 → False := by
  intro p deny
  exact deny (aux799.mpr (aux9501.mp p).2)

theorem c37002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 9502 → ¬ v t A B 801 → False := by
  intro p deny
  exact deny (aux801.mpr (aux9502.mp p).2)

theorem c37005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9503 → ¬ v t A B 38 → False := by
  intro p deny
  have hsw := (aux9503.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 37 38 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9504 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux9504.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 84 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9505 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux9505.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9505 → ¬ v t A B 34 → False := by
  intro p deny
  have hsw := (aux9505.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 33 34 [0, 1, 2, 0, 3, 4, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 9506 → ¬ v t A B 90 → False := by
  intro p deny
  have hsw := (aux9506.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 39 90 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c37020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 41 → ¬ v t A B 9409 → ¬ v t A B 9411 → ¬ v t A B 9413 → ¬ v t A B 9415 → ¬ v t A B 9417 → ¬ v t A B 9419 → ¬ v t A B 9421 → ¬ v t A B 9423 → ¬ v t A B 9425 → ¬ v t A B 9427 → ¬ v t A B 9429 → ¬ v t A B 9431 → ¬ v t A B 9433 → ¬ v t A B 9435 → ¬ v t A B 9437 → ¬ v t A B 9439 → ¬ v t A B 9441 → ¬ v t A B 9443 → ¬ v t A B 9445 → ¬ v t A B 9447 → ¬ v t A B 9449 → ¬ v t A B 9451 → ¬ v t A B 9453 → ¬ v t A B 9455 → ¬ v t A B 9457 → ¬ v t A B 9459 → ¬ v t A B 9461 → ¬ v t A B 9463 → ¬ v t A B 9465 → ¬ v t A B 9467 → ¬ v t A B 9469 → ¬ v t A B 9471 → ¬ v t A B 9473 → ¬ v t A B 9475 → ¬ v t A B 9477 → ¬ v t A B 9479 → ¬ v t A B 9481 → ¬ v t A B 9483 → ¬ v t A B 9485 → ¬ v t A B 9487 → ¬ v t A B 9489 → ¬ v t A B 9491 → ¬ v t A B 9493 → ¬ v t A B 9495 → ¬ v t A B 9497 → ¬ v t A B 9499 → ¬ v t A B 9501 → ¬ v t A B 9503 → ¬ v t A B 9505 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 3, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 9409), (1572864, 9411), (1064960, 9413), (1048576, 9415), (540672, 9417), (524288, 9419), (16384, 9421), (24, 9423), (1572888, 9425), (1064984, 9427), (1048600, 9429), (540696, 9431), (524312, 9433), (16408, 9435), (17, 9437), (1572881, 9439), (1064977, 9441), (1048593, 9443), (540689, 9445), (524305, 9447), (16401, 9449), (16, 9451), (1572880, 9453), (1064976, 9455), (1048592, 9457), (540688, 9459), (524304, 9461), (16400, 9463), (9, 9465), (1572873, 9467), (1064969, 9469), (1048585, 9471), (540681, 9473), (524297, 9475), (16393, 9477), (8, 9479), (1572872, 9481), (1064968, 9483), (1048584, 9485), (540680, 9487), (524296, 9489), (16392, 9491), (1, 9493), (1572865, 9495), (1064961, 9497), (1048577, 9499), (540673, 9501), (524289, 9503), (16385, 9505)]
    (RawFast.sound_cons (P := P) aux9409.mpr (RawFast.sound_cons (P := P) aux9411.mpr (RawFast.sound_cons (P := P) aux9413.mpr (RawFast.sound_cons (P := P) aux9415.mpr (RawFast.sound_cons (P := P) aux9417.mpr (RawFast.sound_cons (P := P) aux9419.mpr (RawFast.sound_cons (P := P) aux9421.mpr (RawFast.sound_cons (P := P) aux9423.mpr (RawFast.sound_cons (P := P) aux9425.mpr (RawFast.sound_cons (P := P) aux9427.mpr (RawFast.sound_cons (P := P) aux9429.mpr (RawFast.sound_cons (P := P) aux9431.mpr (RawFast.sound_cons (P := P) aux9433.mpr (RawFast.sound_cons (P := P) aux9435.mpr (RawFast.sound_cons (P := P) aux9437.mpr (RawFast.sound_cons (P := P) aux9439.mpr (RawFast.sound_cons (P := P) aux9441.mpr (RawFast.sound_cons (P := P) aux9443.mpr (RawFast.sound_cons (P := P) aux9445.mpr (RawFast.sound_cons (P := P) aux9447.mpr (RawFast.sound_cons (P := P) aux9449.mpr (RawFast.sound_cons (P := P) aux9451.mpr (RawFast.sound_cons (P := P) aux9453.mpr (RawFast.sound_cons (P := P) aux9455.mpr (RawFast.sound_cons (P := P) aux9457.mpr (RawFast.sound_cons (P := P) aux9459.mpr (RawFast.sound_cons (P := P) aux9461.mpr (RawFast.sound_cons (P := P) aux9463.mpr (RawFast.sound_cons (P := P) aux9465.mpr (RawFast.sound_cons (P := P) aux9467.mpr (RawFast.sound_cons (P := P) aux9469.mpr (RawFast.sound_cons (P := P) aux9471.mpr (RawFast.sound_cons (P := P) aux9473.mpr (RawFast.sound_cons (P := P) aux9475.mpr (RawFast.sound_cons (P := P) aux9477.mpr (RawFast.sound_cons (P := P) aux9479.mpr (RawFast.sound_cons (P := P) aux9481.mpr (RawFast.sound_cons (P := P) aux9483.mpr (RawFast.sound_cons (P := P) aux9485.mpr (RawFast.sound_cons (P := P) aux9487.mpr (RawFast.sound_cons (P := P) aux9489.mpr (RawFast.sound_cons (P := P) aux9491.mpr (RawFast.sound_cons (P := P) aux9493.mpr (RawFast.sound_cons (P := P) aux9495.mpr (RawFast.sound_cons (P := P) aux9497.mpr (RawFast.sound_cons (P := P) aux9499.mpr (RawFast.sound_cons (P := P) aux9501.mpr (RawFast.sound_cons (P := P) aux9503.mpr (RawFast.sound_cons (P := P) aux9505.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [9409, 9411, 9413, 9415, 9417, 9419, 9421, 9423, 9425, 9427, 9429, 9431, 9433, 9435, 9437, 9439, 9441, 9443, 9445, 9447, 9449, 9451, 9453, 9455, 9457, 9459, 9461, 9463, 9465, 9467, 9469, 9471, 9473, 9475, 9477, 9479, 9481, 9483, 9485, 9487, 9489, 9491, 9493, 9495, 9497, 9499, 9501, 9503, 9505] (by decide +kernel)

theorem c37021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 91 → ¬ v t A B 9410 → ¬ v t A B 9412 → ¬ v t A B 9414 → ¬ v t A B 9416 → ¬ v t A B 9418 → ¬ v t A B 9420 → ¬ v t A B 9422 → ¬ v t A B 9424 → ¬ v t A B 9426 → ¬ v t A B 9428 → ¬ v t A B 9430 → ¬ v t A B 9432 → ¬ v t A B 9434 → ¬ v t A B 9436 → ¬ v t A B 9438 → ¬ v t A B 9440 → ¬ v t A B 9442 → ¬ v t A B 9444 → ¬ v t A B 9446 → ¬ v t A B 9448 → ¬ v t A B 9450 → ¬ v t A B 9452 → ¬ v t A B 9454 → ¬ v t A B 9456 → ¬ v t A B 9458 → ¬ v t A B 9460 → ¬ v t A B 9462 → ¬ v t A B 9464 → ¬ v t A B 9466 → ¬ v t A B 9468 → ¬ v t A B 9470 → ¬ v t A B 9472 → ¬ v t A B 9474 → ¬ v t A B 9476 → ¬ v t A B 9478 → ¬ v t A B 9480 → ¬ v t A B 9482 → ¬ v t A B 9484 → ¬ v t A B 9486 → ¬ v t A B 9488 → ¬ v t A B 9490 → ¬ v t A B 9492 → ¬ v t A B 9494 → ¬ v t A B 9496 → ¬ v t A B 9498 → ¬ v t A B 9500 → ¬ v t A B 9502 → ¬ v t A B 9504 → ¬ v t A B 9506 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 40 91 [0, 1, 2, 1, 3, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 9410), (1572864, 9412), (1064960, 9414), (1048576, 9416), (540672, 9418), (524288, 9420), (16384, 9422), (24, 9424), (1572888, 9426), (1064984, 9428), (1048600, 9430), (540696, 9432), (524312, 9434), (16408, 9436), (17, 9438), (1572881, 9440), (1064977, 9442), (1048593, 9444), (540689, 9446), (524305, 9448), (16401, 9450), (16, 9452), (1572880, 9454), (1064976, 9456), (1048592, 9458), (540688, 9460), (524304, 9462), (16400, 9464), (9, 9466), (1572873, 9468), (1064969, 9470), (1048585, 9472), (540681, 9474), (524297, 9476), (16393, 9478), (8, 9480), (1572872, 9482), (1064968, 9484), (1048584, 9486), (540680, 9488), (524296, 9490), (16392, 9492), (1, 9494), (1572865, 9496), (1064961, 9498), (1048577, 9500), (540673, 9502), (524289, 9504), (16385, 9506)]
    (RawFast.sound_cons (P := P) aux9410.mpr (RawFast.sound_cons (P := P) aux9412.mpr (RawFast.sound_cons (P := P) aux9414.mpr (RawFast.sound_cons (P := P) aux9416.mpr (RawFast.sound_cons (P := P) aux9418.mpr (RawFast.sound_cons (P := P) aux9420.mpr (RawFast.sound_cons (P := P) aux9422.mpr (RawFast.sound_cons (P := P) aux9424.mpr (RawFast.sound_cons (P := P) aux9426.mpr (RawFast.sound_cons (P := P) aux9428.mpr (RawFast.sound_cons (P := P) aux9430.mpr (RawFast.sound_cons (P := P) aux9432.mpr (RawFast.sound_cons (P := P) aux9434.mpr (RawFast.sound_cons (P := P) aux9436.mpr (RawFast.sound_cons (P := P) aux9438.mpr (RawFast.sound_cons (P := P) aux9440.mpr (RawFast.sound_cons (P := P) aux9442.mpr (RawFast.sound_cons (P := P) aux9444.mpr (RawFast.sound_cons (P := P) aux9446.mpr (RawFast.sound_cons (P := P) aux9448.mpr (RawFast.sound_cons (P := P) aux9450.mpr (RawFast.sound_cons (P := P) aux9452.mpr (RawFast.sound_cons (P := P) aux9454.mpr (RawFast.sound_cons (P := P) aux9456.mpr (RawFast.sound_cons (P := P) aux9458.mpr (RawFast.sound_cons (P := P) aux9460.mpr (RawFast.sound_cons (P := P) aux9462.mpr (RawFast.sound_cons (P := P) aux9464.mpr (RawFast.sound_cons (P := P) aux9466.mpr (RawFast.sound_cons (P := P) aux9468.mpr (RawFast.sound_cons (P := P) aux9470.mpr (RawFast.sound_cons (P := P) aux9472.mpr (RawFast.sound_cons (P := P) aux9474.mpr (RawFast.sound_cons (P := P) aux9476.mpr (RawFast.sound_cons (P := P) aux9478.mpr (RawFast.sound_cons (P := P) aux9480.mpr (RawFast.sound_cons (P := P) aux9482.mpr (RawFast.sound_cons (P := P) aux9484.mpr (RawFast.sound_cons (P := P) aux9486.mpr (RawFast.sound_cons (P := P) aux9488.mpr (RawFast.sound_cons (P := P) aux9490.mpr (RawFast.sound_cons (P := P) aux9492.mpr (RawFast.sound_cons (P := P) aux9494.mpr (RawFast.sound_cons (P := P) aux9496.mpr (RawFast.sound_cons (P := P) aux9498.mpr (RawFast.sound_cons (P := P) aux9500.mpr (RawFast.sound_cons (P := P) aux9502.mpr (RawFast.sound_cons (P := P) aux9504.mpr (RawFast.sound_cons (P := P) aux9506.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [9410, 9412, 9414, 9416, 9418, 9420, 9422, 9424, 9426, 9428, 9430, 9432, 9434, 9436, 9438, 9440, 9442, 9444, 9446, 9448, 9450, 9452, 9454, 9456, 9458, 9460, 9462, 9464, 9466, 9468, 9470, 9472, 9474, 9476, 9478, 9480, 9482, 9484, 9486, 9488, 9490, 9492, 9494, 9496, 9498, 9500, 9502, 9504, 9506] (by decide +kernel)

theorem c39041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10315 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10315.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10315 → ¬ v t A B 31 → False := by
  intro p deny
  have hsw := (aux10315.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 30 31 [0, 1, 2, 0, 3, 3, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10315 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10315.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10317 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10317.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10317 → ¬ v t A B 31 → False := by
  intro p deny
  have hsw := (aux10317.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 30 31 [0, 1, 2, 0, 3, 3, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10317 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10317.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10319 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10319.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10319 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10319.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10319 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux10319.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10321 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10321.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10321 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10321.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10323 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10323.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10325 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10325.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10327 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10327.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10329 → ¬ v t A B 4335 → False := by
  intro p deny
  exact deny (aux4335.mpr (aux10329.mp p).2)

theorem c39127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10331 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10331.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10333 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10333.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10335 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10335.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10337 → ¬ v t A B 4339 → False := by
  intro p deny
  exact deny (aux4339.mpr (aux10337.mp p).2)

theorem c39149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10339 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10339.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10341 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10341.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10343 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10343.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10345 → ¬ v t A B 4343 → False := by
  intro p deny
  exact deny (aux4343.mpr (aux10345.mp p).2)

theorem c39181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10347 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10347.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10349 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10349.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10351 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10351.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10353 → ¬ v t A B 4347 → False := by
  intro p deny
  exact deny (aux4347.mpr (aux10353.mp p).2)

theorem c39199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10355 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10355.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10355 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10355.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10357 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10357.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10357 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10357.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10359 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10359.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10359 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux10359.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10359 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10359.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10361 → ¬ v t A B 4351 → False := by
  intro p deny
  exact deny (aux4351.mpr (aux10361.mp p).2)

theorem c39231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10361 → ¬ v t A B 49 → False := by
  intro p deny
  have hsw := (aux10361.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 48 49 [0, 1, 2, 3, 4, 5, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10363 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10363.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10363 → ¬ v t A B 31 → False := by
  intro p deny
  have hsw := (aux10363.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 30 31 [0, 1, 2, 0, 3, 3, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10363 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10363.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10365 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10365.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10365 → ¬ v t A B 31 → False := by
  intro p deny
  have hsw := (aux10365.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 30 31 [0, 1, 2, 0, 3, 3, 4] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10365 → ¬ v t A B 30 → False := by
  intro p deny
  have hsw := (aux10365.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10367 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10367.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10367 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux10367.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 10369 → ¬ v t A B 4355 → False := by
  intro p deny
  exact deny (aux4355.mpr (aux10369.mp p).2)

theorem c39267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 10369 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux10369.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_22 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c39270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 114658) : v t A B 45 → ¬ v t A B 10315 → ¬ v t A B 10317 → ¬ v t A B 10319 → ¬ v t A B 10321 → ¬ v t A B 10323 → ¬ v t A B 10325 → ¬ v t A B 10327 → ¬ v t A B 10329 → ¬ v t A B 10331 → ¬ v t A B 10333 → ¬ v t A B 10335 → ¬ v t A B 10337 → ¬ v t A B 10339 → ¬ v t A B 10341 → ¬ v t A B 10343 → ¬ v t A B 10345 → ¬ v t A B 10347 → ¬ v t A B 10349 → ¬ v t A B 10351 → ¬ v t A B 10353 → ¬ v t A B 10355 → ¬ v t A B 10357 → ¬ v t A B 10359 → ¬ v t A B 10361 → ¬ v t A B 10363 → ¬ v t A B 10365 → ¬ v t A B 10367 → ¬ v t A B 10369 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 3, 4, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 10315), (4, 10317), (8, 10319), (12, 10321), (1572864, 10323), (1572868, 10325), (1572872, 10327), (1572876, 10329), (1064960, 10331), (1064964, 10333), (1064968, 10335), (1064972, 10337), (1048576, 10339), (1048580, 10341), (1048584, 10343), (1048588, 10345), (540672, 10347), (540676, 10349), (540680, 10351), (540684, 10353), (524288, 10355), (524292, 10357), (524296, 10359), (524300, 10361), (16384, 10363), (16388, 10365), (16392, 10367), (16396, 10369)]
    (RawFast.sound_cons (P := P) aux10315.mpr (RawFast.sound_cons (P := P) aux10317.mpr (RawFast.sound_cons (P := P) aux10319.mpr (RawFast.sound_cons (P := P) aux10321.mpr (RawFast.sound_cons (P := P) aux10323.mpr (RawFast.sound_cons (P := P) aux10325.mpr (RawFast.sound_cons (P := P) aux10327.mpr (RawFast.sound_cons (P := P) aux10329.mpr (RawFast.sound_cons (P := P) aux10331.mpr (RawFast.sound_cons (P := P) aux10333.mpr (RawFast.sound_cons (P := P) aux10335.mpr (RawFast.sound_cons (P := P) aux10337.mpr (RawFast.sound_cons (P := P) aux10339.mpr (RawFast.sound_cons (P := P) aux10341.mpr (RawFast.sound_cons (P := P) aux10343.mpr (RawFast.sound_cons (P := P) aux10345.mpr (RawFast.sound_cons (P := P) aux10347.mpr (RawFast.sound_cons (P := P) aux10349.mpr (RawFast.sound_cons (P := P) aux10351.mpr (RawFast.sound_cons (P := P) aux10353.mpr (RawFast.sound_cons (P := P) aux10355.mpr (RawFast.sound_cons (P := P) aux10357.mpr (RawFast.sound_cons (P := P) aux10359.mpr (RawFast.sound_cons (P := P) aux10361.mpr (RawFast.sound_cons (P := P) aux10363.mpr (RawFast.sound_cons (P := P) aux10365.mpr (RawFast.sound_cons (P := P) aux10367.mpr (RawFast.sound_cons (P := P) aux10369.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [10315, 10317, 10319, 10321, 10323, 10325, 10327, 10329, 10331, 10333, 10335, 10337, 10339, 10341, 10343, 10345, 10347, 10349, 10351, 10353, 10355, 10357, 10359, 10361, 10363, 10365, 10367, 10369] (by decide +kernel)

end Section6Pilot.Assemble114658
