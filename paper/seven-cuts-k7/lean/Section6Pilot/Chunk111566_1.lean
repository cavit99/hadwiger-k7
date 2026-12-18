import Section6Pilot.Base111566
namespace Section6Pilot.Assemble111566
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask111566 Attach111566 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem c44269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11225 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux11225.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11225 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux11225.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 2, 3, 0, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11226 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11226.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11227 → ¬ v t A B 811 → False := by
  intro p deny
  exact deny (aux811.mpr (aux11227.mp p).2)

theorem c44277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11228 → ¬ v t A B 813 → False := by
  intro p deny
  exact deny (aux813.mpr (aux11228.mp p).2)

theorem c44278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11229 → ¬ v t A B 815 → False := by
  intro p deny
  exact deny (aux815.mpr (aux11229.mp p).2)

theorem c44279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11230 → ¬ v t A B 817 → False := by
  intro p deny
  exact deny (aux817.mpr (aux11230.mp p).2)

theorem c44280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11231 → ¬ v t A B 603 → False := by
  intro p deny
  exact deny (aux603.mpr (aux11231.mp p).2)

theorem c44282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11232 → ¬ v t A B 605 → False := by
  intro p deny
  exact deny (aux605.mpr (aux11232.mp p).2)

theorem c44284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11233 → ¬ v t A B 821 → False := by
  intro p deny
  exact deny (aux821.mpr (aux11233.mp p).2)

theorem c44285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11234 → ¬ v t A B 823 → False := by
  intro p deny
  exact deny (aux823.mpr (aux11234.mp p).2)

theorem c44286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11235 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux11235.mp p).2)

theorem c44288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11236 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux11236.mp p).2)

theorem c44291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11237 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux11237.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11238 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11238.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11239 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux11239.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11240 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11240.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11240 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux11240.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11241 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux11241.mp p).2)

theorem c44312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11242 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux11242.mp p).2)

theorem c44314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11243 → ¬ v t A B 681 → False := by
  intro p deny
  exact deny (aux681.mpr (aux11243.mp p).2)

theorem c44316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11244 → ¬ v t A B 683 → False := by
  intro p deny
  exact deny (aux683.mpr (aux11244.mp p).2)

theorem c44320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11245 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux11245.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11246 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux11246.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11247 → ¬ v t A B 707 → False := by
  intro p deny
  exact deny (aux707.mpr (aux11247.mp p).2)

theorem c44328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11248 → ¬ v t A B 709 → False := by
  intro p deny
  exact deny (aux709.mpr (aux11248.mp p).2)

theorem c44333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11249 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux11249.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11250 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux11250.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 63 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11251 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux11251.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11252 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11252.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11253 → ¬ v t A B 52 → False := by
  intro p deny
  have hsw := (aux11253.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 51 52 [0, 1, 2, 3, 4, 1, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11253 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11253.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11253 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux11253.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11254 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11254.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11254 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11254.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11255 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11255.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11256 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11256.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11257 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11257.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11258 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11258.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11259 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11259.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11259 → ¬ v t A B 36 → False := by
  intro p deny
  have hsw := (aux11259.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 2, 3, 0, 4] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11260 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11260.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11261 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11261.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11262 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11262.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11263 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11263.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11264 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11264.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11265 → ¬ v t A B 52 → False := by
  intro p deny
  have hsw := (aux11265.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 51 52 [0, 1, 2, 3, 4, 1, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11265 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux11265.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11265 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux11265.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11266 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux11266.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 11266 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux11266.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_19 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 0, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c44398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 47 → ¬ v t A B 11169 → ¬ v t A B 11171 → ¬ v t A B 11173 → ¬ v t A B 11175 → ¬ v t A B 11177 → ¬ v t A B 11179 → ¬ v t A B 11181 → ¬ v t A B 11183 → ¬ v t A B 11185 → ¬ v t A B 11187 → ¬ v t A B 11189 → ¬ v t A B 11191 → ¬ v t A B 11193 → ¬ v t A B 11195 → ¬ v t A B 11197 → ¬ v t A B 11199 → ¬ v t A B 11201 → ¬ v t A B 11203 → ¬ v t A B 11205 → ¬ v t A B 11207 → ¬ v t A B 11209 → ¬ v t A B 11211 → ¬ v t A B 11213 → ¬ v t A B 11215 → ¬ v t A B 11217 → ¬ v t A B 11219 → ¬ v t A B 11221 → ¬ v t A B 11223 → ¬ v t A B 11225 → ¬ v t A B 11227 → ¬ v t A B 11229 → ¬ v t A B 11231 → ¬ v t A B 11233 → ¬ v t A B 11235 → ¬ v t A B 11237 → ¬ v t A B 11239 → ¬ v t A B 11241 → ¬ v t A B 11243 → ¬ v t A B 11245 → ¬ v t A B 11247 → ¬ v t A B 11249 → ¬ v t A B 11251 → ¬ v t A B 11253 → ¬ v t A B 11255 → ¬ v t A B 11257 → ¬ v t A B 11259 → ¬ v t A B 11261 → ¬ v t A B 11263 → ¬ v t A B 11265 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 3, 4, 0, 2] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 0, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 11169), (393216, 11171), (262176, 11173), (262144, 11175), (131104, 11177), (131072, 11179), (32, 11181), (3072, 11183), (396288, 11185), (265248, 11187), (265216, 11189), (134176, 11191), (134144, 11193), (3104, 11195), (2049, 11197), (395265, 11199), (264225, 11201), (264193, 11203), (133153, 11205), (133121, 11207), (2081, 11209), (2048, 11211), (395264, 11213), (264224, 11215), (264192, 11217), (133152, 11219), (133120, 11221), (2080, 11223), (1025, 11225), (394241, 11227), (263201, 11229), (263169, 11231), (132129, 11233), (132097, 11235), (1057, 11237), (1024, 11239), (394240, 11241), (263200, 11243), (263168, 11245), (132128, 11247), (132096, 11249), (1056, 11251), (1, 11253), (393217, 11255), (262177, 11257), (262145, 11259), (131105, 11261), (131073, 11263), (33, 11265)]
    (RawFast.sound_cons (P := P) aux11169.mpr (RawFast.sound_cons (P := P) aux11171.mpr (RawFast.sound_cons (P := P) aux11173.mpr (RawFast.sound_cons (P := P) aux11175.mpr (RawFast.sound_cons (P := P) aux11177.mpr (RawFast.sound_cons (P := P) aux11179.mpr (RawFast.sound_cons (P := P) aux11181.mpr (RawFast.sound_cons (P := P) aux11183.mpr (RawFast.sound_cons (P := P) aux11185.mpr (RawFast.sound_cons (P := P) aux11187.mpr (RawFast.sound_cons (P := P) aux11189.mpr (RawFast.sound_cons (P := P) aux11191.mpr (RawFast.sound_cons (P := P) aux11193.mpr (RawFast.sound_cons (P := P) aux11195.mpr (RawFast.sound_cons (P := P) aux11197.mpr (RawFast.sound_cons (P := P) aux11199.mpr (RawFast.sound_cons (P := P) aux11201.mpr (RawFast.sound_cons (P := P) aux11203.mpr (RawFast.sound_cons (P := P) aux11205.mpr (RawFast.sound_cons (P := P) aux11207.mpr (RawFast.sound_cons (P := P) aux11209.mpr (RawFast.sound_cons (P := P) aux11211.mpr (RawFast.sound_cons (P := P) aux11213.mpr (RawFast.sound_cons (P := P) aux11215.mpr (RawFast.sound_cons (P := P) aux11217.mpr (RawFast.sound_cons (P := P) aux11219.mpr (RawFast.sound_cons (P := P) aux11221.mpr (RawFast.sound_cons (P := P) aux11223.mpr (RawFast.sound_cons (P := P) aux11225.mpr (RawFast.sound_cons (P := P) aux11227.mpr (RawFast.sound_cons (P := P) aux11229.mpr (RawFast.sound_cons (P := P) aux11231.mpr (RawFast.sound_cons (P := P) aux11233.mpr (RawFast.sound_cons (P := P) aux11235.mpr (RawFast.sound_cons (P := P) aux11237.mpr (RawFast.sound_cons (P := P) aux11239.mpr (RawFast.sound_cons (P := P) aux11241.mpr (RawFast.sound_cons (P := P) aux11243.mpr (RawFast.sound_cons (P := P) aux11245.mpr (RawFast.sound_cons (P := P) aux11247.mpr (RawFast.sound_cons (P := P) aux11249.mpr (RawFast.sound_cons (P := P) aux11251.mpr (RawFast.sound_cons (P := P) aux11253.mpr (RawFast.sound_cons (P := P) aux11255.mpr (RawFast.sound_cons (P := P) aux11257.mpr (RawFast.sound_cons (P := P) aux11259.mpr (RawFast.sound_cons (P := P) aux11261.mpr (RawFast.sound_cons (P := P) aux11263.mpr (RawFast.sound_cons (P := P) aux11265.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11169, 11171, 11173, 11175, 11177, 11179, 11181, 11183, 11185, 11187, 11189, 11191, 11193, 11195, 11197, 11199, 11201, 11203, 11205, 11207, 11209, 11211, 11213, 11215, 11217, 11219, 11221, 11223, 11225, 11227, 11229, 11231, 11233, 11235, 11237, 11239, 11241, 11243, 11245, 11247, 11249, 11251, 11253, 11255, 11257, 11259, 11261, 11263, 11265] (by decide +kernel)

theorem c44399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 109 → ¬ v t A B 11170 → ¬ v t A B 11172 → ¬ v t A B 11174 → ¬ v t A B 11176 → ¬ v t A B 11178 → ¬ v t A B 11180 → ¬ v t A B 11182 → ¬ v t A B 11184 → ¬ v t A B 11186 → ¬ v t A B 11188 → ¬ v t A B 11190 → ¬ v t A B 11192 → ¬ v t A B 11194 → ¬ v t A B 11196 → ¬ v t A B 11198 → ¬ v t A B 11200 → ¬ v t A B 11202 → ¬ v t A B 11204 → ¬ v t A B 11206 → ¬ v t A B 11208 → ¬ v t A B 11210 → ¬ v t A B 11212 → ¬ v t A B 11214 → ¬ v t A B 11216 → ¬ v t A B 11218 → ¬ v t A B 11220 → ¬ v t A B 11222 → ¬ v t A B 11224 → ¬ v t A B 11226 → ¬ v t A B 11228 → ¬ v t A B 11230 → ¬ v t A B 11232 → ¬ v t A B 11234 → ¬ v t A B 11236 → ¬ v t A B 11238 → ¬ v t A B 11240 → ¬ v t A B 11242 → ¬ v t A B 11244 → ¬ v t A B 11246 → ¬ v t A B 11248 → ¬ v t A B 11250 → ¬ v t A B 11252 → ¬ v t A B 11254 → ¬ v t A B 11256 → ¬ v t A B 11258 → ¬ v t A B 11260 → ¬ v t A B 11262 → ¬ v t A B 11264 → ¬ v t A B 11266 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 46 109 [0, 1, 2, 3, 4, 0, 2] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 0, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 11170), (393216, 11172), (262176, 11174), (262144, 11176), (131104, 11178), (131072, 11180), (32, 11182), (3072, 11184), (396288, 11186), (265248, 11188), (265216, 11190), (134176, 11192), (134144, 11194), (3104, 11196), (2049, 11198), (395265, 11200), (264225, 11202), (264193, 11204), (133153, 11206), (133121, 11208), (2081, 11210), (2048, 11212), (395264, 11214), (264224, 11216), (264192, 11218), (133152, 11220), (133120, 11222), (2080, 11224), (1025, 11226), (394241, 11228), (263201, 11230), (263169, 11232), (132129, 11234), (132097, 11236), (1057, 11238), (1024, 11240), (394240, 11242), (263200, 11244), (263168, 11246), (132128, 11248), (132096, 11250), (1056, 11252), (1, 11254), (393217, 11256), (262177, 11258), (262145, 11260), (131105, 11262), (131073, 11264), (33, 11266)]
    (RawFast.sound_cons (P := P) aux11170.mpr (RawFast.sound_cons (P := P) aux11172.mpr (RawFast.sound_cons (P := P) aux11174.mpr (RawFast.sound_cons (P := P) aux11176.mpr (RawFast.sound_cons (P := P) aux11178.mpr (RawFast.sound_cons (P := P) aux11180.mpr (RawFast.sound_cons (P := P) aux11182.mpr (RawFast.sound_cons (P := P) aux11184.mpr (RawFast.sound_cons (P := P) aux11186.mpr (RawFast.sound_cons (P := P) aux11188.mpr (RawFast.sound_cons (P := P) aux11190.mpr (RawFast.sound_cons (P := P) aux11192.mpr (RawFast.sound_cons (P := P) aux11194.mpr (RawFast.sound_cons (P := P) aux11196.mpr (RawFast.sound_cons (P := P) aux11198.mpr (RawFast.sound_cons (P := P) aux11200.mpr (RawFast.sound_cons (P := P) aux11202.mpr (RawFast.sound_cons (P := P) aux11204.mpr (RawFast.sound_cons (P := P) aux11206.mpr (RawFast.sound_cons (P := P) aux11208.mpr (RawFast.sound_cons (P := P) aux11210.mpr (RawFast.sound_cons (P := P) aux11212.mpr (RawFast.sound_cons (P := P) aux11214.mpr (RawFast.sound_cons (P := P) aux11216.mpr (RawFast.sound_cons (P := P) aux11218.mpr (RawFast.sound_cons (P := P) aux11220.mpr (RawFast.sound_cons (P := P) aux11222.mpr (RawFast.sound_cons (P := P) aux11224.mpr (RawFast.sound_cons (P := P) aux11226.mpr (RawFast.sound_cons (P := P) aux11228.mpr (RawFast.sound_cons (P := P) aux11230.mpr (RawFast.sound_cons (P := P) aux11232.mpr (RawFast.sound_cons (P := P) aux11234.mpr (RawFast.sound_cons (P := P) aux11236.mpr (RawFast.sound_cons (P := P) aux11238.mpr (RawFast.sound_cons (P := P) aux11240.mpr (RawFast.sound_cons (P := P) aux11242.mpr (RawFast.sound_cons (P := P) aux11244.mpr (RawFast.sound_cons (P := P) aux11246.mpr (RawFast.sound_cons (P := P) aux11248.mpr (RawFast.sound_cons (P := P) aux11250.mpr (RawFast.sound_cons (P := P) aux11252.mpr (RawFast.sound_cons (P := P) aux11254.mpr (RawFast.sound_cons (P := P) aux11256.mpr (RawFast.sound_cons (P := P) aux11258.mpr (RawFast.sound_cons (P := P) aux11260.mpr (RawFast.sound_cons (P := P) aux11262.mpr (RawFast.sound_cons (P := P) aux11264.mpr (RawFast.sound_cons (P := P) aux11266.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11170, 11172, 11174, 11176, 11178, 11180, 11182, 11184, 11186, 11188, 11190, 11192, 11194, 11196, 11198, 11200, 11202, 11204, 11206, 11208, 11210, 11212, 11214, 11216, 11218, 11220, 11222, 11224, 11226, 11228, 11230, 11232, 11234, 11236, 11238, 11240, 11242, 11244, 11246, 11248, 11250, 11252, 11254, 11256, 11258, 11260, 11262, 11264, 11266] (by decide +kernel)

theorem c48067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12601 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12601.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12601 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12601.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12601 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux12601.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12602 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux12602.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12602 → ¬ v t A B 73 → False := by
  intro p deny
  have hsw := (aux12602.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 10 73 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12603 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12603.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12603 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12603.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12604 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12604.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12604 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12604.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12604 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12604.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12605 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12605.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12605 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12605.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12606 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12606.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12606 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12606.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12606 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12606.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12607 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12607.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12607 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux12607.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12608 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12608.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12608 → ¬ v t A B 96 → False := by
  intro p deny
  have hsw := (aux12608.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 96 [0, 1, 2, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12608 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12608.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12608 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux12608.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 63 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12609 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12609.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12609 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12609.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12610 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12610.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12610 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12610.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12610 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12610.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12611 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12611.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12611 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12611.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12611 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux12611.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12612 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12612.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12612 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12612.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12612 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux12612.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12613 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12613.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12613 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12613.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12613 → ¬ v t A B 11 → False := by
  intro p deny
  have hsw := (aux12613.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 10 11 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12614 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12614.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12614 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12614.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12614 → ¬ v t A B 73 → False := by
  intro p deny
  have hsw := (aux12614.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 10 73 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12615 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12615.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12615 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12615.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12615 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12615.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12616 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12616.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12616 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12616.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12616 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12616.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12617 → ¬ v t A B 753 → False := by
  intro p deny
  exact deny (aux753.mpr (aux12617.mp p).2)

theorem c48179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12618 → ¬ v t A B 755 → False := by
  intro p deny
  exact deny (aux755.mpr (aux12618.mp p).2)

theorem c48180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12619 → ¬ v t A B 757 → False := by
  intro p deny
  exact deny (aux757.mpr (aux12619.mp p).2)

theorem c48181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12620 → ¬ v t A B 759 → False := by
  intro p deny
  exact deny (aux759.mpr (aux12620.mp p).2)

theorem c48182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12621 → ¬ v t A B 555 → False := by
  intro p deny
  exact deny (aux555.mpr (aux12621.mp p).2)

theorem c48183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12621 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12621.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12622 → ¬ v t A B 557 → False := by
  intro p deny
  exact deny (aux557.mpr (aux12622.mp p).2)

theorem c48185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12622 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12622.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12623 → ¬ v t A B 763 → False := by
  intro p deny
  exact deny (aux763.mpr (aux12623.mp p).2)

theorem c48187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12624 → ¬ v t A B 765 → False := by
  intro p deny
  exact deny (aux765.mpr (aux12624.mp p).2)

theorem c48188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12625 → ¬ v t A B 559 → False := by
  intro p deny
  exact deny (aux559.mpr (aux12625.mp p).2)

theorem c48189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12625 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12625.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12626 → ¬ v t A B 561 → False := by
  intro p deny
  exact deny (aux561.mpr (aux12626.mp p).2)

theorem c48191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12626 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12626.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12627 → ¬ v t A B 769 → False := by
  intro p deny
  exact deny (aux769.mpr (aux12627.mp p).2)

theorem c48193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12627 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12627.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12628 → ¬ v t A B 771 → False := by
  intro p deny
  exact deny (aux771.mpr (aux12628.mp p).2)

theorem c48195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12628 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12628.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12629 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12629.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12629 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12629.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12629 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12629.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12630 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12630.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12630 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12630.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12630 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12630.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12631 → ¬ v t A B 775 → False := by
  intro p deny
  exact deny (aux775.mpr (aux12631.mp p).2)

theorem c48205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12632 → ¬ v t A B 777 → False := by
  intro p deny
  exact deny (aux777.mpr (aux12632.mp p).2)

theorem c48206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12633 → ¬ v t A B 779 → False := by
  intro p deny
  exact deny (aux779.mpr (aux12633.mp p).2)

theorem c48207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12634 → ¬ v t A B 781 → False := by
  intro p deny
  exact deny (aux781.mpr (aux12634.mp p).2)

theorem c48208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12635 → ¬ v t A B 571 → False := by
  intro p deny
  exact deny (aux571.mpr (aux12635.mp p).2)

theorem c48209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12635 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12635.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12636 → ¬ v t A B 573 → False := by
  intro p deny
  exact deny (aux573.mpr (aux12636.mp p).2)

theorem c48211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12636 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12636.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12637 → ¬ v t A B 785 → False := by
  intro p deny
  exact deny (aux785.mpr (aux12637.mp p).2)

theorem c48213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12638 → ¬ v t A B 787 → False := by
  intro p deny
  exact deny (aux787.mpr (aux12638.mp p).2)

theorem c48214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12639 → ¬ v t A B 575 → False := by
  intro p deny
  exact deny (aux575.mpr (aux12639.mp p).2)

theorem c48215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12639 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12639.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12640 → ¬ v t A B 577 → False := by
  intro p deny
  exact deny (aux577.mpr (aux12640.mp p).2)

theorem c48217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12640 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12640.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12641 → ¬ v t A B 791 → False := by
  intro p deny
  exact deny (aux791.mpr (aux12641.mp p).2)

theorem c48219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12641 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12641.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12642 → ¬ v t A B 793 → False := by
  intro p deny
  exact deny (aux793.mpr (aux12642.mp p).2)

theorem c48221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12642 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12642.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12643 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12643.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12643 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12643.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12643 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux12643.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12644 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux12644.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12644 → ¬ v t A B 73 → False := by
  intro p deny
  have hsw := (aux12644.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 10 73 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12645 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux12645.mp p).2)

theorem c48239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12645 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12645.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12646 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux12646.mp p).2)

theorem c48241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12646 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12646.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12647 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux12647.mp p).2)

theorem c48243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12647 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12647.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12648 → ¬ v t A B 679 → False := by
  intro p deny
  exact deny (aux679.mpr (aux12648.mp p).2)

theorem c48245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12648 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12648.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12649 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12649.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12649 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux12649.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12650 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12650.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12650 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12650.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12650 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux12650.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 63 [0, 0, 1, 1, 2, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12651 → ¬ v t A B 703 → False := by
  intro p deny
  exact deny (aux703.mpr (aux12651.mp p).2)

theorem c48255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12651 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12651.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12652 → ¬ v t A B 705 → False := by
  intro p deny
  exact deny (aux705.mpr (aux12652.mp p).2)

theorem c48257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12652 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12652.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12653 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12653.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12653 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12653.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12653 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux12653.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12654 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12654.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12654 → ¬ v t A B 74 → False := by
  intro p deny
  have hsw := (aux12654.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 74 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12654 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux12654.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 65 [0, 0, 1, 1, 2, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12655 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12655.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12655 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux12655.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 0, 1, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12655 → ¬ v t A B 11 → False := by
  intro p deny
  have hsw := (aux12655.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 10 11 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12656 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12656.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12656 → ¬ v t A B 73 → False := by
  intro p deny
  have hsw := (aux12656.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 10 73 [0, 0, 1, 2, 3, 0, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12657 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12657.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12657 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12657.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12657 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12657.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12658 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12658.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12658 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12658.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12658 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12658.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12659 → ¬ v t A B 811 → False := by
  intro p deny
  exact deny (aux811.mpr (aux12659.mp p).2)

theorem c48283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12660 → ¬ v t A B 813 → False := by
  intro p deny
  exact deny (aux813.mpr (aux12660.mp p).2)

theorem c48284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12661 → ¬ v t A B 815 → False := by
  intro p deny
  exact deny (aux815.mpr (aux12661.mp p).2)

theorem c48285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12662 → ¬ v t A B 817 → False := by
  intro p deny
  exact deny (aux817.mpr (aux12662.mp p).2)

theorem c48286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12663 → ¬ v t A B 603 → False := by
  intro p deny
  exact deny (aux603.mpr (aux12663.mp p).2)

theorem c48287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12663 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12663.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12664 → ¬ v t A B 605 → False := by
  intro p deny
  exact deny (aux605.mpr (aux12664.mp p).2)

theorem c48289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12664 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12664.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12665 → ¬ v t A B 821 → False := by
  intro p deny
  exact deny (aux821.mpr (aux12665.mp p).2)

theorem c48291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12666 → ¬ v t A B 823 → False := by
  intro p deny
  exact deny (aux823.mpr (aux12666.mp p).2)

theorem c48292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12667 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux12667.mp p).2)

theorem c48293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12667 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12667.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12668 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux12668.mp p).2)

theorem c48295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12668 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12668.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12669 → ¬ v t A B 827 → False := by
  intro p deny
  exact deny (aux827.mpr (aux12669.mp p).2)

theorem c48297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12669 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12669.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12670 → ¬ v t A B 829 → False := by
  intro p deny
  exact deny (aux829.mpr (aux12670.mp p).2)

theorem c48299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12670 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12670.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12671 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12671.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12671 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12671.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12671 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux12671.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 1, 2, 3, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12672 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12672.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12672 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12672.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12672 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12672.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12672 → ¬ v t A B 72 → False := by
  intro p deny
  have hsw := (aux12672.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 9 72 [0, 0, 1, 1, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12673 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12673.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12674 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux12674.mp p).2)

theorem c48319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12674 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12674.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12675 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12675.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12676 → ¬ v t A B 683 → False := by
  intro p deny
  exact deny (aux683.mpr (aux12676.mp p).2)

theorem c48323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12676 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12676.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12677 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12677.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12677 → ¬ v t A B 7 → False := by
  intro p deny
  have hsw := (aux12677.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 6 7 [0, 0, 1, 1, 2, 3, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12678 → ¬ v t A B 99 → False := by
  intro p deny
  have hsw := (aux12678.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 36 99 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12678 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12678.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12678 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux12678.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 6 69 [0, 0, 1, 1, 2, 3, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12679 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12679.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12680 → ¬ v t A B 709 → False := by
  intro p deny
  exact deny (aux709.mpr (aux12680.mp p).2)

theorem c48335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12680 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12680.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12681 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12681.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12681 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12681.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12682 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12682.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12682 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12682.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12682 → ¬ v t A B 72 → False := by
  intro p deny
  have hsw := (aux12682.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 9 72 [0, 0, 1, 1, 2, 3, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12683 → ¬ v t A B 20 → False := by
  intro p deny
  have hsw := (aux12683.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 19 20 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12684 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12684.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12684 → ¬ v t A B 82 → False := by
  intro p deny
  have hsw := (aux12684.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 19 82 [0, 0, 1, 2, 3, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12685 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12685.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12685 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12685.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12685 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12685.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12686 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12686.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12686 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12686.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12686 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12686.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12686 → ¬ v t A B 96 → False := by
  intro p deny
  have hsw := (aux12686.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 96 [0, 1, 2, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12687 → ¬ v t A B 847 → False := by
  intro p deny
  exact deny (aux847.mpr (aux12687.mp p).2)

theorem c48369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12687 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12687.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12688 → ¬ v t A B 849 → False := by
  intro p deny
  exact deny (aux849.mpr (aux12688.mp p).2)

theorem c48371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12688 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12688.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12689 → ¬ v t A B 851 → False := by
  intro p deny
  exact deny (aux851.mpr (aux12689.mp p).2)

theorem c48373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12689 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12689.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12690 → ¬ v t A B 853 → False := by
  intro p deny
  exact deny (aux853.mpr (aux12690.mp p).2)

theorem c48375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12690 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12690.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12691 → ¬ v t A B 37 → False := by
  intro p deny
  have hsw := (aux12691.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 36 37 [0, 1, 2, 2, 3, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12691 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12691.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12692 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12692.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12692 → ¬ v t A B 96 → False := by
  intro p deny
  have hsw := (aux12692.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 33 96 [0, 1, 2, 2, 3, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12693 → ¬ v t A B 857 → False := by
  intro p deny
  exact deny (aux857.mpr (aux12693.mp p).2)

theorem c48385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12693 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12693.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12694 → ¬ v t A B 859 → False := by
  intro p deny
  exact deny (aux859.mpr (aux12694.mp p).2)

theorem c48387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12694 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12694.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12695 → ¬ v t A B 39 → False := by
  intro p deny
  have hsw := (aux12695.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 38 39 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12695 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12695.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12696 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12696.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12696 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12696.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12697 → ¬ v t A B 51 → False := by
  intro p deny
  have hsw := (aux12697.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 50 51 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12697 → ¬ v t A B 48 → False := by
  intro p deny
  have hsw := (aux12697.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 47 48 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12697 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux12697.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 3, 4, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12698 → ¬ v t A B 113 → False := by
  intro p deny
  have hsw := (aux12698.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 50 113 [0, 1, 2, 3, 4, 1, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12698 → ¬ v t A B 110 → False := by
  intro p deny
  have hsw := (aux12698.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 47 110 [0, 1, 2, 3, 4, 0, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12698 → ¬ v t A B 109 → False := by
  intro p deny
  have hsw := (aux12698.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 109 [0, 1, 2, 3, 4, 0, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c48404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 52 → ¬ v t A B 12601 → ¬ v t A B 12603 → ¬ v t A B 12605 → ¬ v t A B 12607 → ¬ v t A B 12609 → ¬ v t A B 12611 → ¬ v t A B 12613 → ¬ v t A B 12615 → ¬ v t A B 12617 → ¬ v t A B 12619 → ¬ v t A B 12621 → ¬ v t A B 12623 → ¬ v t A B 12625 → ¬ v t A B 12627 → ¬ v t A B 12629 → ¬ v t A B 12631 → ¬ v t A B 12633 → ¬ v t A B 12635 → ¬ v t A B 12637 → ¬ v t A B 12639 → ¬ v t A B 12641 → ¬ v t A B 12643 → ¬ v t A B 12645 → ¬ v t A B 12647 → ¬ v t A B 12649 → ¬ v t A B 12651 → ¬ v t A B 12653 → ¬ v t A B 12655 → ¬ v t A B 12657 → ¬ v t A B 12659 → ¬ v t A B 12661 → ¬ v t A B 12663 → ¬ v t A B 12665 → ¬ v t A B 12667 → ¬ v t A B 12669 → ¬ v t A B 12671 → ¬ v t A B 12673 → ¬ v t A B 12675 → ¬ v t A B 12677 → ¬ v t A B 12679 → ¬ v t A B 12681 → ¬ v t A B 12683 → ¬ v t A B 12685 → ¬ v t A B 12687 → ¬ v t A B 12689 → ¬ v t A B 12691 → ¬ v t A B 12693 → ¬ v t A B 12695 → ¬ v t A B 12697 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 2, 3, 4, 1, 3] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 1, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 12601), (393216, 12603), (262176, 12605), (262144, 12607), (131104, 12609), (131072, 12611), (32, 12613), (3072, 12615), (396288, 12617), (265248, 12619), (265216, 12621), (134176, 12623), (134144, 12625), (3104, 12627), (2049, 12629), (395265, 12631), (264225, 12633), (264193, 12635), (133153, 12637), (133121, 12639), (2081, 12641), (2048, 12643), (395264, 12645), (264224, 12647), (264192, 12649), (133152, 12651), (133120, 12653), (2080, 12655), (1025, 12657), (394241, 12659), (263201, 12661), (263169, 12663), (132129, 12665), (132097, 12667), (1057, 12669), (1024, 12671), (394240, 12673), (263200, 12675), (263168, 12677), (132128, 12679), (132096, 12681), (1056, 12683), (1, 12685), (393217, 12687), (262177, 12689), (262145, 12691), (131105, 12693), (131073, 12695), (33, 12697)]
    (RawFast.sound_cons (P := P) aux12601.mpr (RawFast.sound_cons (P := P) aux12603.mpr (RawFast.sound_cons (P := P) aux12605.mpr (RawFast.sound_cons (P := P) aux12607.mpr (RawFast.sound_cons (P := P) aux12609.mpr (RawFast.sound_cons (P := P) aux12611.mpr (RawFast.sound_cons (P := P) aux12613.mpr (RawFast.sound_cons (P := P) aux12615.mpr (RawFast.sound_cons (P := P) aux12617.mpr (RawFast.sound_cons (P := P) aux12619.mpr (RawFast.sound_cons (P := P) aux12621.mpr (RawFast.sound_cons (P := P) aux12623.mpr (RawFast.sound_cons (P := P) aux12625.mpr (RawFast.sound_cons (P := P) aux12627.mpr (RawFast.sound_cons (P := P) aux12629.mpr (RawFast.sound_cons (P := P) aux12631.mpr (RawFast.sound_cons (P := P) aux12633.mpr (RawFast.sound_cons (P := P) aux12635.mpr (RawFast.sound_cons (P := P) aux12637.mpr (RawFast.sound_cons (P := P) aux12639.mpr (RawFast.sound_cons (P := P) aux12641.mpr (RawFast.sound_cons (P := P) aux12643.mpr (RawFast.sound_cons (P := P) aux12645.mpr (RawFast.sound_cons (P := P) aux12647.mpr (RawFast.sound_cons (P := P) aux12649.mpr (RawFast.sound_cons (P := P) aux12651.mpr (RawFast.sound_cons (P := P) aux12653.mpr (RawFast.sound_cons (P := P) aux12655.mpr (RawFast.sound_cons (P := P) aux12657.mpr (RawFast.sound_cons (P := P) aux12659.mpr (RawFast.sound_cons (P := P) aux12661.mpr (RawFast.sound_cons (P := P) aux12663.mpr (RawFast.sound_cons (P := P) aux12665.mpr (RawFast.sound_cons (P := P) aux12667.mpr (RawFast.sound_cons (P := P) aux12669.mpr (RawFast.sound_cons (P := P) aux12671.mpr (RawFast.sound_cons (P := P) aux12673.mpr (RawFast.sound_cons (P := P) aux12675.mpr (RawFast.sound_cons (P := P) aux12677.mpr (RawFast.sound_cons (P := P) aux12679.mpr (RawFast.sound_cons (P := P) aux12681.mpr (RawFast.sound_cons (P := P) aux12683.mpr (RawFast.sound_cons (P := P) aux12685.mpr (RawFast.sound_cons (P := P) aux12687.mpr (RawFast.sound_cons (P := P) aux12689.mpr (RawFast.sound_cons (P := P) aux12691.mpr (RawFast.sound_cons (P := P) aux12693.mpr (RawFast.sound_cons (P := P) aux12695.mpr (RawFast.sound_cons (P := P) aux12697.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [12601, 12603, 12605, 12607, 12609, 12611, 12613, 12615, 12617, 12619, 12621, 12623, 12625, 12627, 12629, 12631, 12633, 12635, 12637, 12639, 12641, 12643, 12645, 12647, 12649, 12651, 12653, 12655, 12657, 12659, 12661, 12663, 12665, 12667, 12669, 12671, 12673, 12675, 12677, 12679, 12681, 12683, 12685, 12687, 12689, 12691, 12693, 12695, 12697] (by decide +kernel)

theorem c48405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 114 → ¬ v t A B 12602 → ¬ v t A B 12604 → ¬ v t A B 12606 → ¬ v t A B 12608 → ¬ v t A B 12610 → ¬ v t A B 12612 → ¬ v t A B 12614 → ¬ v t A B 12616 → ¬ v t A B 12618 → ¬ v t A B 12620 → ¬ v t A B 12622 → ¬ v t A B 12624 → ¬ v t A B 12626 → ¬ v t A B 12628 → ¬ v t A B 12630 → ¬ v t A B 12632 → ¬ v t A B 12634 → ¬ v t A B 12636 → ¬ v t A B 12638 → ¬ v t A B 12640 → ¬ v t A B 12642 → ¬ v t A B 12644 → ¬ v t A B 12646 → ¬ v t A B 12648 → ¬ v t A B 12650 → ¬ v t A B 12652 → ¬ v t A B 12654 → ¬ v t A B 12656 → ¬ v t A B 12658 → ¬ v t A B 12660 → ¬ v t A B 12662 → ¬ v t A B 12664 → ¬ v t A B 12666 → ¬ v t A B 12668 → ¬ v t A B 12670 → ¬ v t A B 12672 → ¬ v t A B 12674 → ¬ v t A B 12676 → ¬ v t A B 12678 → ¬ v t A B 12680 → ¬ v t A B 12682 → ¬ v t A B 12684 → ¬ v t A B 12686 → ¬ v t A B 12688 → ¬ v t A B 12690 → ¬ v t A B 12692 → ¬ v t A B 12694 → ¬ v t A B 12696 → ¬ v t A B 12698 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 51 114 [0, 1, 2, 3, 4, 1, 3] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 1, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 12602), (393216, 12604), (262176, 12606), (262144, 12608), (131104, 12610), (131072, 12612), (32, 12614), (3072, 12616), (396288, 12618), (265248, 12620), (265216, 12622), (134176, 12624), (134144, 12626), (3104, 12628), (2049, 12630), (395265, 12632), (264225, 12634), (264193, 12636), (133153, 12638), (133121, 12640), (2081, 12642), (2048, 12644), (395264, 12646), (264224, 12648), (264192, 12650), (133152, 12652), (133120, 12654), (2080, 12656), (1025, 12658), (394241, 12660), (263201, 12662), (263169, 12664), (132129, 12666), (132097, 12668), (1057, 12670), (1024, 12672), (394240, 12674), (263200, 12676), (263168, 12678), (132128, 12680), (132096, 12682), (1056, 12684), (1, 12686), (393217, 12688), (262177, 12690), (262145, 12692), (131105, 12694), (131073, 12696), (33, 12698)]
    (RawFast.sound_cons (P := P) aux12602.mpr (RawFast.sound_cons (P := P) aux12604.mpr (RawFast.sound_cons (P := P) aux12606.mpr (RawFast.sound_cons (P := P) aux12608.mpr (RawFast.sound_cons (P := P) aux12610.mpr (RawFast.sound_cons (P := P) aux12612.mpr (RawFast.sound_cons (P := P) aux12614.mpr (RawFast.sound_cons (P := P) aux12616.mpr (RawFast.sound_cons (P := P) aux12618.mpr (RawFast.sound_cons (P := P) aux12620.mpr (RawFast.sound_cons (P := P) aux12622.mpr (RawFast.sound_cons (P := P) aux12624.mpr (RawFast.sound_cons (P := P) aux12626.mpr (RawFast.sound_cons (P := P) aux12628.mpr (RawFast.sound_cons (P := P) aux12630.mpr (RawFast.sound_cons (P := P) aux12632.mpr (RawFast.sound_cons (P := P) aux12634.mpr (RawFast.sound_cons (P := P) aux12636.mpr (RawFast.sound_cons (P := P) aux12638.mpr (RawFast.sound_cons (P := P) aux12640.mpr (RawFast.sound_cons (P := P) aux12642.mpr (RawFast.sound_cons (P := P) aux12644.mpr (RawFast.sound_cons (P := P) aux12646.mpr (RawFast.sound_cons (P := P) aux12648.mpr (RawFast.sound_cons (P := P) aux12650.mpr (RawFast.sound_cons (P := P) aux12652.mpr (RawFast.sound_cons (P := P) aux12654.mpr (RawFast.sound_cons (P := P) aux12656.mpr (RawFast.sound_cons (P := P) aux12658.mpr (RawFast.sound_cons (P := P) aux12660.mpr (RawFast.sound_cons (P := P) aux12662.mpr (RawFast.sound_cons (P := P) aux12664.mpr (RawFast.sound_cons (P := P) aux12666.mpr (RawFast.sound_cons (P := P) aux12668.mpr (RawFast.sound_cons (P := P) aux12670.mpr (RawFast.sound_cons (P := P) aux12672.mpr (RawFast.sound_cons (P := P) aux12674.mpr (RawFast.sound_cons (P := P) aux12676.mpr (RawFast.sound_cons (P := P) aux12678.mpr (RawFast.sound_cons (P := P) aux12680.mpr (RawFast.sound_cons (P := P) aux12682.mpr (RawFast.sound_cons (P := P) aux12684.mpr (RawFast.sound_cons (P := P) aux12686.mpr (RawFast.sound_cons (P := P) aux12688.mpr (RawFast.sound_cons (P := P) aux12690.mpr (RawFast.sound_cons (P := P) aux12692.mpr (RawFast.sound_cons (P := P) aux12694.mpr (RawFast.sound_cons (P := P) aux12696.mpr (RawFast.sound_cons (P := P) aux12698.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [12602, 12604, 12606, 12608, 12610, 12612, 12614, 12616, 12618, 12620, 12622, 12624, 12626, 12628, 12630, 12632, 12634, 12636, 12638, 12640, 12642, 12644, 12646, 12648, 12650, 12652, 12654, 12656, 12658, 12660, 12662, 12664, 12666, 12668, 12670, 12672, 12674, 12676, 12678, 12680, 12682, 12684, 12686, 12688, 12690, 12692, 12694, 12696, 12698] (by decide +kernel)

theorem c49088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12986 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12986.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12988 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux12988.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12990 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12990.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12992 → ¬ v t A B 771 → False := by
  intro p deny
  exact deny (aux771.mpr (aux12992.mp p).2)

theorem c49136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12994 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12994.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12996 → ¬ v t A B 793 → False := by
  intro p deny
  exact deny (aux793.mpr (aux12996.mp p).2)

theorem c49152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 12998 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux12998.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13000 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13000.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 13 76 [0, 0, 1, 2, 3, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13002 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux13002.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13004 → ¬ v t A B 829 → False := by
  intro p deny
  exact deny (aux829.mpr (aux13004.mp p).2)

theorem c49188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13006 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux13006.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13008 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13008.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 20 83 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13010 → ¬ v t A B 101 → False := by
  intro p deny
  have hsw := (aux13010.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 38 101 [0, 1, 2, 2, 3, 1, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13012 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux13012.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13014 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux13014.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13016 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux13016.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13018 → ¬ v t A B 553 → False := by
  intro p deny
  exact deny (aux553.mpr (aux13018.mp p).2)

theorem c49255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13020 → ¬ v t A B 989 → False := by
  intro p deny
  exact deny (aux989.mpr (aux13020.mp p).2)

theorem c49258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13022 → ¬ v t A B 569 → False := by
  intro p deny
  exact deny (aux569.mpr (aux13022.mp p).2)

theorem c49261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13024 → ¬ v t A B 995 → False := by
  intro p deny
  exact deny (aux995.mpr (aux13024.mp p).2)

theorem c49266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13026 → ¬ v t A B 585 → False := by
  intro p deny
  exact deny (aux585.mpr (aux13026.mp p).2)

theorem c49272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13028 → ¬ v t A B 1001 → False := by
  intro p deny
  exact deny (aux1001.mpr (aux13028.mp p).2)

theorem c49276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13030 → ¬ v t A B 601 → False := by
  intro p deny
  exact deny (aux601.mpr (aux13030.mp p).2)

theorem c49279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13032 → ¬ v t A B 1007 → False := by
  intro p deny
  exact deny (aux1007.mpr (aux13032.mp p).2)

theorem c49286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13034 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13034.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 20 83 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13036 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13036.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 20 83 [0, 0, 1, 2, 3, 4, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13038 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux13038.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13040 → ¬ v t A B 111 → False := by
  intro p deny
  have hsw := (aux13040.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 48 111 [0, 1, 2, 3, 4, 0, 4] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 1, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c49305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 115 → ¬ v t A B 12986 → ¬ v t A B 12988 → ¬ v t A B 12990 → ¬ v t A B 12992 → ¬ v t A B 12994 → ¬ v t A B 12996 → ¬ v t A B 12998 → ¬ v t A B 13000 → ¬ v t A B 13002 → ¬ v t A B 13004 → ¬ v t A B 13006 → ¬ v t A B 13008 → ¬ v t A B 13010 → ¬ v t A B 13012 → ¬ v t A B 13014 → ¬ v t A B 13016 → ¬ v t A B 13018 → ¬ v t A B 13020 → ¬ v t A B 13022 → ¬ v t A B 13024 → ¬ v t A B 13026 → ¬ v t A B 13028 → ¬ v t A B 13030 → ¬ v t A B 13032 → ¬ v t A B 13034 → ¬ v t A B 13036 → ¬ v t A B 13038 → ¬ v t A B 13040 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 52 115 [0, 1, 2, 3, 4, 1, 4] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 1, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 12986), (32, 12988), (3072, 12990), (3104, 12992), (2049, 12994), (2081, 12996), (2048, 12998), (2080, 13000), (1025, 13002), (1057, 13004), (1024, 13006), (1056, 13008), (1, 13010), (33, 13012), (524288, 13014), (524320, 13016), (527360, 13018), (527392, 13020), (526337, 13022), (526369, 13024), (526336, 13026), (526368, 13028), (525313, 13030), (525345, 13032), (525312, 13034), (525344, 13036), (524289, 13038), (524321, 13040)]
    (RawFast.sound_cons (P := P) aux12986.mpr (RawFast.sound_cons (P := P) aux12988.mpr (RawFast.sound_cons (P := P) aux12990.mpr (RawFast.sound_cons (P := P) aux12992.mpr (RawFast.sound_cons (P := P) aux12994.mpr (RawFast.sound_cons (P := P) aux12996.mpr (RawFast.sound_cons (P := P) aux12998.mpr (RawFast.sound_cons (P := P) aux13000.mpr (RawFast.sound_cons (P := P) aux13002.mpr (RawFast.sound_cons (P := P) aux13004.mpr (RawFast.sound_cons (P := P) aux13006.mpr (RawFast.sound_cons (P := P) aux13008.mpr (RawFast.sound_cons (P := P) aux13010.mpr (RawFast.sound_cons (P := P) aux13012.mpr (RawFast.sound_cons (P := P) aux13014.mpr (RawFast.sound_cons (P := P) aux13016.mpr (RawFast.sound_cons (P := P) aux13018.mpr (RawFast.sound_cons (P := P) aux13020.mpr (RawFast.sound_cons (P := P) aux13022.mpr (RawFast.sound_cons (P := P) aux13024.mpr (RawFast.sound_cons (P := P) aux13026.mpr (RawFast.sound_cons (P := P) aux13028.mpr (RawFast.sound_cons (P := P) aux13030.mpr (RawFast.sound_cons (P := P) aux13032.mpr (RawFast.sound_cons (P := P) aux13034.mpr (RawFast.sound_cons (P := P) aux13036.mpr (RawFast.sound_cons (P := P) aux13038.mpr (RawFast.sound_cons (P := P) aux13040.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [12986, 12988, 12990, 12992, 12994, 12996, 12998, 13000, 13002, 13004, 13006, 13008, 13010, 13012, 13014, 13016, 13018, 13020, 13022, 13024, 13026, 13028, 13030, 13032, 13034, 13036, 13038, 13040] (by decide +kernel)

theorem c50949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13653 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux13653.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 1, 2, 2, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c50969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13655 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13655.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c50977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13657 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13657.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c50989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13659 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux13659.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 1, 2, 2, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13661 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13661.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13663 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13663.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13665 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux13665.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 0, 1, 2, 3, 4, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13667 → ¬ v t A B 60 → False := by
  intro p deny
  have hsw := (aux13667.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 59 60 [0, 1, 2, 3, 4, 5, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13669 → ¬ v t A B 847 → False := by
  intro p deny
  exact deny (aux847.mpr (aux13669.mp p).2)

theorem c51058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13671 → ¬ v t A B 851 → False := by
  intro p deny
  exact deny (aux851.mpr (aux13671.mp p).2)

theorem c51063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13673 → ¬ v t A B 60 → False := by
  intro p deny
  have hsw := (aux13673.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 59 60 [0, 1, 2, 3, 4, 5, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13675 → ¬ v t A B 857 → False := by
  intro p deny
  exact deny (aux857.mpr (aux13675.mp p).2)

theorem c51075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13677 → ¬ v t A B 60 → False := by
  intro p deny
  have hsw := (aux13677.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 59 60 [0, 1, 2, 3, 4, 5, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13679 → ¬ v t A B 60 → False := by
  intro p deny
  have hsw := (aux13679.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 59 60 [0, 1, 2, 3, 4, 5, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13681 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux13681.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 1, 2, 2, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13683 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13683.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13685 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13685.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13687 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux13687.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 0, 1, 1, 2, 2, 1] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13689 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13689.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13691 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13691.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13693 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux13693.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 0, 1, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13695 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux13695.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13697 → ¬ v t A B 1419 → False := by
  intro p deny
  exact deny (aux1419.mpr (aux13697.mp p).2)

theorem c51152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13699 → ¬ v t A B 1423 → False := by
  intro p deny
  exact deny (aux1423.mpr (aux13699.mp p).2)

theorem c51155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13701 → ¬ v t A B 40 → False := by
  intro p deny
  have hsw := (aux13701.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 39 40 [0, 1, 2, 2, 3, 3, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13703 → ¬ v t A B 1431 → False := by
  intro p deny
  exact deny (aux1431.mpr (aux13703.mp p).2)

theorem c51160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13705 → ¬ v t A B 1435 → False := by
  intro p deny
  exact deny (aux1435.mpr (aux13705.mp p).2)

theorem c51164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13707 → ¬ v t A B 1439 → False := by
  intro p deny
  exact deny (aux1439.mpr (aux13707.mp p).2)

theorem c51165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13707 → ¬ v t A B 55 → False := by
  intro p deny
  have hsw := (aux13707.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 54 55 [0, 1, 2, 3, 4, 4, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 56 → ¬ v t A B 13653 → ¬ v t A B 13655 → ¬ v t A B 13657 → ¬ v t A B 13659 → ¬ v t A B 13661 → ¬ v t A B 13663 → ¬ v t A B 13665 → ¬ v t A B 13667 → ¬ v t A B 13669 → ¬ v t A B 13671 → ¬ v t A B 13673 → ¬ v t A B 13675 → ¬ v t A B 13677 → ¬ v t A B 13679 → ¬ v t A B 13681 → ¬ v t A B 13683 → ¬ v t A B 13685 → ¬ v t A B 13687 → ¬ v t A B 13689 → ¬ v t A B 13691 → ¬ v t A B 13693 → ¬ v t A B 13695 → ¬ v t A B 13697 → ¬ v t A B 13699 → ¬ v t A B 13701 → ¬ v t A B 13703 → ¬ v t A B 13705 → ¬ v t A B 13707 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 3] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 4, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 13653), (393216, 13655), (262176, 13657), (262144, 13659), (131104, 13661), (131072, 13663), (32, 13665), (1, 13667), (393217, 13669), (262177, 13671), (262145, 13673), (131105, 13675), (131073, 13677), (33, 13679), (16384, 13681), (409600, 13683), (278560, 13685), (278528, 13687), (147488, 13689), (147456, 13691), (16416, 13693), (16385, 13695), (409601, 13697), (278561, 13699), (278529, 13701), (147489, 13703), (147457, 13705), (16417, 13707)]
    (RawFast.sound_cons (P := P) aux13653.mpr (RawFast.sound_cons (P := P) aux13655.mpr (RawFast.sound_cons (P := P) aux13657.mpr (RawFast.sound_cons (P := P) aux13659.mpr (RawFast.sound_cons (P := P) aux13661.mpr (RawFast.sound_cons (P := P) aux13663.mpr (RawFast.sound_cons (P := P) aux13665.mpr (RawFast.sound_cons (P := P) aux13667.mpr (RawFast.sound_cons (P := P) aux13669.mpr (RawFast.sound_cons (P := P) aux13671.mpr (RawFast.sound_cons (P := P) aux13673.mpr (RawFast.sound_cons (P := P) aux13675.mpr (RawFast.sound_cons (P := P) aux13677.mpr (RawFast.sound_cons (P := P) aux13679.mpr (RawFast.sound_cons (P := P) aux13681.mpr (RawFast.sound_cons (P := P) aux13683.mpr (RawFast.sound_cons (P := P) aux13685.mpr (RawFast.sound_cons (P := P) aux13687.mpr (RawFast.sound_cons (P := P) aux13689.mpr (RawFast.sound_cons (P := P) aux13691.mpr (RawFast.sound_cons (P := P) aux13693.mpr (RawFast.sound_cons (P := P) aux13695.mpr (RawFast.sound_cons (P := P) aux13697.mpr (RawFast.sound_cons (P := P) aux13699.mpr (RawFast.sound_cons (P := P) aux13701.mpr (RawFast.sound_cons (P := P) aux13703.mpr (RawFast.sound_cons (P := P) aux13705.mpr (RawFast.sound_cons (P := P) aux13707.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [13653, 13655, 13657, 13659, 13661, 13663, 13665, 13667, 13669, 13671, 13673, 13675, 13677, 13679, 13681, 13683, 13685, 13687, 13689, 13691, 13693, 13695, 13697, 13699, 13701, 13703, 13705, 13707] (by decide +kernel)

theorem c51555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13901 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13901.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13903 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13903.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13905 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13905.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13907 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux13907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 61 62 [0, 1, 2, 3, 4, 5, 5] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13909 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13909.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13911 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13913 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13913.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13915 → ¬ v t A B 1559 → False := by
  intro p deny
  exact deny (aux1559.mpr (aux13915.mp p).2)

theorem c51633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13917 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13917.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13919 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13919.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13921 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13921.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13923 → ¬ v t A B 1563 → False := by
  intro p deny
  exact deny (aux1563.mpr (aux13923.mp p).2)

theorem c51655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13925 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13927 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13927.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13929 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13929.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13931 → ¬ v t A B 1567 → False := by
  intro p deny
  exact deny (aux1567.mpr (aux13931.mp p).2)

theorem c51687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13933 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13933.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13935 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13935.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13937 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13937.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13939 → ¬ v t A B 1571 → False := by
  intro p deny
  exact deny (aux1571.mpr (aux13939.mp p).2)

theorem c51709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13941 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13941.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13943 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13943.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13945 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13945.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13947 → ¬ v t A B 1017 → False := by
  intro p deny
  exact deny (aux1017.mpr (aux13947.mp p).2)

theorem c51745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13949 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux13949.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 0, 1, 1, 2, 2, 2] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13951 → ¬ v t A B 17 → False := by
  intro p deny
  have hsw := (aux13951.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 16 17 [0, 0, 1, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 13953 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux13953.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 2, 3, 3, 3] (fun i => Paired.flip pair_20 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

theorem c51770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13955 → ¬ v t A B 1439 → False := by
  intro p deny
  exact deny (aux1439.mpr (aux13955.mp p).2)

theorem c51774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 111566) : v t A B 57 → ¬ v t A B 13901 → ¬ v t A B 13903 → ¬ v t A B 13905 → ¬ v t A B 13907 → ¬ v t A B 13909 → ¬ v t A B 13911 → ¬ v t A B 13913 → ¬ v t A B 13915 → ¬ v t A B 13917 → ¬ v t A B 13919 → ¬ v t A B 13921 → ¬ v t A B 13923 → ¬ v t A B 13925 → ¬ v t A B 13927 → ¬ v t A B 13929 → ¬ v t A B 13931 → ¬ v t A B 13933 → ¬ v t A B 13935 → ¬ v t A B 13937 → ¬ v t A B 13939 → ¬ v t A B 13941 → ¬ v t A B 13943 → ¬ v t A B 13945 → ¬ v t A B 13947 → ¬ v t A B 13949 → ¬ v t A B 13951 → ¬ v t A B 13953 → ¬ v t A B 13955 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 13901), (32, 13903), (1, 13905), (33, 13907), (1572864, 13909), (1572896, 13911), (1572865, 13913), (1572897, 13915), (1064960, 13917), (1064992, 13919), (1064961, 13921), (1064993, 13923), (1048576, 13925), (1048608, 13927), (1048577, 13929), (1048609, 13931), (540672, 13933), (540704, 13935), (540673, 13937), (540705, 13939), (524288, 13941), (524320, 13943), (524289, 13945), (524321, 13947), (16384, 13949), (16416, 13951), (16385, 13953), (16417, 13955)]
    (RawFast.sound_cons (P := P) aux13901.mpr (RawFast.sound_cons (P := P) aux13903.mpr (RawFast.sound_cons (P := P) aux13905.mpr (RawFast.sound_cons (P := P) aux13907.mpr (RawFast.sound_cons (P := P) aux13909.mpr (RawFast.sound_cons (P := P) aux13911.mpr (RawFast.sound_cons (P := P) aux13913.mpr (RawFast.sound_cons (P := P) aux13915.mpr (RawFast.sound_cons (P := P) aux13917.mpr (RawFast.sound_cons (P := P) aux13919.mpr (RawFast.sound_cons (P := P) aux13921.mpr (RawFast.sound_cons (P := P) aux13923.mpr (RawFast.sound_cons (P := P) aux13925.mpr (RawFast.sound_cons (P := P) aux13927.mpr (RawFast.sound_cons (P := P) aux13929.mpr (RawFast.sound_cons (P := P) aux13931.mpr (RawFast.sound_cons (P := P) aux13933.mpr (RawFast.sound_cons (P := P) aux13935.mpr (RawFast.sound_cons (P := P) aux13937.mpr (RawFast.sound_cons (P := P) aux13939.mpr (RawFast.sound_cons (P := P) aux13941.mpr (RawFast.sound_cons (P := P) aux13943.mpr (RawFast.sound_cons (P := P) aux13945.mpr (RawFast.sound_cons (P := P) aux13947.mpr (RawFast.sound_cons (P := P) aux13949.mpr (RawFast.sound_cons (P := P) aux13951.mpr (RawFast.sound_cons (P := P) aux13953.mpr (RawFast.sound_cons (P := P) aux13955.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [13901, 13903, 13905, 13907, 13909, 13911, 13913, 13915, 13917, 13919, 13921, 13923, 13925, 13927, 13929, 13931, 13933, 13935, 13937, 13939, 13941, 13943, 13945, 13947, 13949, 13951, 13953, 13955] (by decide +kernel)

end Section6Pilot.Assemble111566
