import Section6Pilot.AttachBase104096
namespace Section6Pilot.Attach104096
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask104096 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
theorem row39276 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39277 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [176, 179] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 11 80 = [176, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39278 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [15, 18] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 11 80 = [15, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39280 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39281 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 9 84 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39282 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 9 84 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39283 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [202, 273] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 42 20 = [202, 273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39284 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [41, 112] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 42 20 = [41, 112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39285 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [267, 277] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 42 68 = [267, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39286 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [106, 116] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 42 68 = [106, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39287 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [205, 278] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 42 80 = [205, 278] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39289 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [252, 297] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 34 84 = [252, 297] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39290 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [91, 136] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 34 84 = [91, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39293 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 7 72 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39294 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39296 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39319 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [203, 204, 275, 276] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 10 20 = [203, 204, 275, 276] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39320 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [42, 43, 114, 115] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 10 20 = [42, 43, 114, 115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39321 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 829 → positive (val t A B rest) [207, 209, 281, 284] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 94 10 80 = [207, 209, 281, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39322 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 830 → positive (val t A B rest) [46, 48, 120, 123] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 94 10 80 = [46, 48, 120, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39415 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39416 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39417 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 21 42 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39418 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 42 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39419 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [214] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 21 104 = [214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39420 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [53] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 104 = [53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39421 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [215] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 21 40 = [215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39422 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [54] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 40 = [54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39423 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [222] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 5 104 = [222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39424 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 5 104 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39425 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39426 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39427 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39428 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39429 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [166, 170] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 7 96 = [166, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39430 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39431 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 3 104 = [183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39433 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 21 10 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39434 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 10 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39435 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 5 42 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39436 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 5 42 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39439 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [212, 216] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 21 72 = [212, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39440 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [51, 55] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 72 = [51, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39442 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [42, 56] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 21 96 = [42, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39444 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 5 40 = [62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39445 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [237, 242] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 6 104 = [237, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39446 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [76, 81] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 6 104 = [76, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39447 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 17 42 = [267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39449 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [272, 273] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 20 42 = [272, 273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39450 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [111, 112] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 20 42 = [111, 112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39453 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [183, 301] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 20 104 = [183, 301] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39454 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [22, 140] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 20 104 = [22, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39455 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 11 68 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39456 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 11 68 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39458 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [12, 15, 19] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 11 96 = [12, 15, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39493 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [207, 210, 226, 230] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 5 96 = [207, 210, 226, 230] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39496 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 832 → positive (val t A B rest) [21, 23, 139, 141] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 110 20 40 = [21, 23, 139, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39521 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 831 → positive (val t A B rest) [172, 173, 174, 274, 275, 276] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 110 20 10 = [172, 173, 174, 274, 275, 276] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39607 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39608 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39609 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 7 112 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39610 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39611 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [170] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 7 96 = [170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39612 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39613 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 84 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39614 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 84 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39615 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 112 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39616 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39617 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 80 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39618 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [18] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 80 = [18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39619 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [195] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 3 112 = [195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39620 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [34] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 3 112 = [34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39621 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39625 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39626 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39629 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 20 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39630 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 20 = [12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39631 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [175, 177] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 48 = [175, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39632 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [14, 16] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 48 = [14, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39633 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 68 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39634 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39635 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [173, 180] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 11 96 = [173, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39636 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 11 96 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39637 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 3 84 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39638 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39639 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 3 104 = [183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39645 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [214, 222] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 5 104 = [214, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39646 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [53, 61] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 104 = [53, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39647 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 5 112 = [207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39648 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39649 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [237, 242] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 6 104 = [237, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39650 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [76, 81] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 6 104 = [76, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39651 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [232, 246] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 6 112 = [232, 246] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39652 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [71, 85] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 6 112 = [71, 85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39656 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 9 112 = [71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39657 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [272, 274] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 10 84 = [272, 274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39658 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [111, 113] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 10 84 = [111, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39659 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [207, 281] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 10 112 = [207, 281] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39660 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [46, 120] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 10 112 = [46, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39675 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 833 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 126 5 42 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39676 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 834 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 126 5 42 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39805 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [819, 821, 823, 825, 827, 829, 831, 833] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 819) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 819) (rev := false) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 821) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 821) (rev := false) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 823) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 823) (rev := false) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 825) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 825) (rev := false) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 827) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 827) (rev := false) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 829) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 829) (rev := false) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 831) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 831) (rev := false) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 833) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 833) (rev := false) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)

theorem row39806 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [820, 822, 824, 826, 828, 830, 832, 834] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 820) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 820) (rev := true) (d := 14) (i := 113) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 822) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 822) (rev := true) (d := 14) (i := 97) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 824) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 824) (rev := true) (d := 14) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 826) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 826) (rev := true) (d := 14) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 828) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 828) (rev := true) (d := 14) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 830) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 830) (rev := true) (d := 14) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 832) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 832) (rev := true) (d := 14) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 834) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 834) (rev := true) (d := 14) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)

theorem row39807 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 42 5 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39808 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 42 5 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39809 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [162, 214, 222] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 104 5 = [162, 214, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39810 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [1, 53, 61] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 104 5 = [1, 53, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39811 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [166, 207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 112 5 = [166, 207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39812 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [5, 46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 112 5 = [5, 46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39813 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [172, 252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 84 9 = [172, 252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39814 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [11, 91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 84 9 = [11, 91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39815 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [176, 232, 261] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 112 9 = [176, 232, 261] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39816 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [15, 71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 112 9 = [15, 71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39823 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [163, 164, 215, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 40 5 = [163, 164, 215, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39824 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [2, 3, 54, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 40 5 = [2, 3, 54, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39827 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [170, 203, 210, 217, 230] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 96 5 = [170, 203, 210, 217, 230] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39831 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [173, 174, 253, 255, 256] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 20 9 = [173, 174, 253, 255, 256] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39832 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [12, 13, 92, 94, 95] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 20 9 = [12, 13, 92, 94, 95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39835 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [175, 177, 233, 260, 262] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 48 9 = [175, 177, 233, 260, 262] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39837 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [175, 178, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 68 9 = [175, 178, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39838 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [14, 17, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 68 9 = [14, 17, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39839 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [173, 180, 235, 255, 265] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 96 9 = [173, 180, 235, 255, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39840 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [12, 19, 74, 94, 104] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 96 9 = [12, 19, 74, 94, 104] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39843 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 835 → positive (val t A B rest) [165, 168, 212, 216, 219, 225, 228] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 13 72 5 = [165, 168, 212, 216, 219, 225, 228] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39844 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 836 → positive (val t A B rest) [4, 7, 51, 55, 58, 64, 67] := by
  intro hv
  have hr : Selector.realizes t B A 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 13 72 5 = [4, 7, 51, 55, 58, 64, 67] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39919 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 42 21 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39920 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 42 21 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39921 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [214] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 104 21 = [214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39922 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [53] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 21 = [53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39923 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [215] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 40 21 = [215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39924 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [54] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 40 21 = [54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39925 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 10 21 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39926 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 10 21 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39927 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 42 5 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39928 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 42 5 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39931 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [212, 216] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 72 21 = [212, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39932 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [51, 55] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 72 21 = [51, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39933 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [203, 217] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 96 21 = [203, 217] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39935 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [162, 222] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 104 5 = [162, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39936 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [1, 61] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 5 = [1, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39939 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [272, 273] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 42 20 = [272, 273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39940 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [111, 112] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 42 20 = [111, 112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39942 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [76, 130] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 17 = [76, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39944 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [22, 140] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 104 20 = [22, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39945 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [172, 173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 11 20 = [172, 173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39946 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 11 20 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39967 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [163, 164, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 40 5 = [163, 164, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39968 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [2, 3, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 40 5 = [2, 3, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39969 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [182, 184, 300, 302] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 40 20 = [182, 184, 300, 302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row39970 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 838 → positive (val t A B rest) [21, 23, 139, 141] := by
  intro hv
  have hr : Selector.realizes t B A 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 29 40 20 = [21, 23, 139, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row39971 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 837 → positive (val t A B rest) [207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 29 10 5 = [207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40059 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 7 40 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40060 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40061 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [202, 214, 215] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 21 40 = [202, 214, 215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40062 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [41, 53, 54] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 21 40 = [41, 53, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40063 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [172, 252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 84 9 = [172, 252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40064 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [11, 91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 9 = [11, 91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40065 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [182, 272, 300] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 84 40 = [182, 272, 300] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40066 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [21, 111, 139] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 40 = [21, 111, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40067 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [185, 274, 297, 303] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 84 8 = [185, 274, 297, 303] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40068 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [24, 113, 136, 142] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 84 8 = [24, 113, 136, 142] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40069 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [205, 206, 222, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 5 40 = [205, 206, 222, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40070 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [44, 45, 61, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 5 40 = [44, 45, 61, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40075 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [173, 174, 253, 255, 256] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 20 9 = [173, 174, 253, 255, 256] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40076 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [12, 13, 92, 94, 95] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 20 9 = [12, 13, 92, 94, 95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40077 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [175, 178, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 68 9 = [175, 178, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40078 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [14, 17, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 68 9 = [14, 17, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40079 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [183, 184, 273, 301, 302] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 20 40 = [183, 184, 273, 301, 302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40080 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [22, 23, 112, 140, 141] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 20 40 = [22, 23, 112, 140, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40082 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 840 → positive (val t A B rest) [28, 106, 116, 129, 150] := by
  intro hv
  have hr : Selector.realizes t B A 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 45 68 40 = [28, 106, 116, 129, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40097 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 839 → positive (val t A B rest) [202, 203, 204, 205, 206, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 45 10 5 = [202, 203, 204, 205, 206, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40177 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 7 40 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40178 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40179 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [165, 166, 167] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 7 48 = [165, 166, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40180 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40181 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [172, 173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 11 20 = [172, 173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40182 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 11 20 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40183 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [175, 176, 177] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 11 48 = [175, 176, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40184 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [14, 15, 16] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 11 48 = [14, 15, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40185 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 10 21 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40186 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 10 21 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40187 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [212, 214, 216] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 72 21 = [212, 214, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40188 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [51, 53, 55] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 72 21 = [51, 53, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40197 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [207, 208, 225, 226, 227] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 5 48 = [207, 208, 225, 226, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40207 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [252, 253, 254, 255, 256] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 9 20 = [252, 253, 254, 255, 256] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40208 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [91, 92, 93, 94, 95] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 9 20 = [91, 92, 93, 94, 95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40209 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [232, 233, 260, 261, 262] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 9 48 = [232, 233, 260, 261, 262] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40216 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [46, 47, 119, 120, 121] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 10 48 = [46, 47, 119, 120, 121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40227 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [182, 183, 184, 185, 186, 187, 188] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 3 20 = [182, 183, 184, 185, 186, 187, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40231 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [205, 206, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 10 5 = [205, 206, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40232 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [44, 45, 46, 47, 48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 10 5 = [44, 45, 46, 47, 48, 49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40236 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [41, 44, 45, 53, 54, 61, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 5 40 = [41, 44, 45, 53, 54, 61, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40237 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 841 → positive (val t A B rest) [172, 175, 178, 252, 254, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 61 68 9 = [172, 175, 178, 252, 254, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40238 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 842 → positive (val t A B rest) [11, 14, 17, 91, 93, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 61 68 9 = [11, 14, 17, 91, 93, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40339 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 7 72 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40340 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40341 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 11 68 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40342 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 11 68 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40343 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 42 5 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40344 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 42 5 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40345 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [212, 214, 216] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 21 72 = [212, 214, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40346 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [51, 53, 55] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 21 72 = [51, 53, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40347 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [267, 272, 277] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 42 68 = [267, 272, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40348 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [106, 111, 116] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 42 68 = [106, 111, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40367 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [252, 254, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 9 68 = [252, 254, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40368 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [91, 93, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 9 68 = [91, 93, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40372 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [76, 78, 127, 130, 133] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 17 72 = [76, 78, 127, 130, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40376 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 844 → positive (val t A B rest) [91, 96, 126, 136, 146] := by
  intro hv
  have hr : Selector.realizes t B A 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 77 34 68 = [91, 96, 126, 136, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40389 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [203, 204, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 10 5 = [203, 204, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40397 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 843 → positive (val t A B rest) [172, 173, 174, 252, 253, 254, 255, 256] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 77 20 9 = [172, 173, 174, 252, 253, 254, 255, 256] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40501 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 11 84 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40502 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 11 84 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40503 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 21 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40504 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 21 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40505 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [272] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 84 = [272] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40506 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [111] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 84 = [111] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40507 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [273] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 20 = [273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40508 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 20 = [112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40509 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [274] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 10 84 = [274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40510 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 10 84 = [113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40511 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 11 20 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40512 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 11 20 = [12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40513 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 11 68 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40514 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40515 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [176, 179] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 11 80 = [176, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40516 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [15, 18] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 11 80 = [15, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40517 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 3 84 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40518 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40519 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 10 21 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40520 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 10 21 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40521 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 5 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40522 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 5 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40523 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 34 21 = [212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40524 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 34 21 = [51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40525 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [214, 215] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 40 21 = [214, 215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40526 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [53, 54] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 40 21 = [53, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40527 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 9 84 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40528 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 9 84 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40529 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 17 = [267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40533 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [267, 277] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 68 = [267, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40534 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [106, 116] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 42 68 = [106, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40535 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [205, 278] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 42 80 = [205, 278] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40537 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [252, 297] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 34 84 = [252, 297] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40538 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [91, 136] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 34 84 = [91, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40539 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [182, 300] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 40 84 = [182, 300] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40540 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [21, 139] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 40 84 = [21, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40541 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 845 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 93 7 72 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40542 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40582 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 846 → positive (val t A B rest) [22, 23, 140, 141] := by
  intro hv
  have hr : Selector.realizes t B A 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 93 40 20 = [22, 23, 140, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40693 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40694 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40695 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [214] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 21 104 = [214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40696 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [53] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 104 = [53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40697 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [222] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 5 104 = [222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40698 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 104 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40699 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40700 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40701 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40702 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40703 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [166, 170] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 7 96 = [166, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40704 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40705 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 3 104 = [183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40706 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [22, 29] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 3 104 = [22, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40707 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [202, 215] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 21 40 = [202, 215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40708 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [41, 54] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 40 = [41, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40709 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [212, 216] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 21 72 = [212, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40710 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [51, 55] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 72 = [51, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40711 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [203, 217] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 21 96 = [203, 217] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40712 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [42, 56] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 21 96 = [42, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40713 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [237, 242] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 6 104 = [237, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40715 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [237, 291] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 17 104 = [237, 291] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40717 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [183, 301] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 20 104 = [183, 301] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40719 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 11 68 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40720 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 11 68 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40721 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [173, 176, 180] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 11 96 = [173, 176, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40722 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [12, 15, 19] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 11 96 = [12, 15, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40745 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [205, 206, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 5 40 = [205, 206, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40746 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [44, 45, 62, 63] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 40 = [44, 45, 62, 63] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40747 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [207, 210, 226, 230] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 5 96 = [207, 210, 226, 230] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40748 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [46, 49, 65, 69] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 5 96 = [46, 49, 65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40757 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 847 → positive (val t A B rest) [252, 254, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 109 9 68 = [252, 254, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40758 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 848 → positive (val t A B rest) [91, 93, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 109 9 68 = [91, 93, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40841 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40842 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40843 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 112 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40844 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40845 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [170] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 96 = [170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40846 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40847 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 84 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40848 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 84 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40849 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 112 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40850 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40851 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 80 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40852 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [18] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 80 = [18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40853 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [195] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 3 112 = [195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40854 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [34] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 3 112 = [34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40855 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40857 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [165, 167] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 48 = [165, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40858 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 48 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40859 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40860 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40863 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 20 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40864 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 20 = [12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40865 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [175, 177] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 48 = [175, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40866 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [14, 16] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 48 = [14, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40867 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 11 68 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40868 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40871 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 3 84 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40872 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40874 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [22, 29] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 3 104 = [22, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40879 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [214, 222] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 5 104 = [214, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40880 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [53, 61] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 5 104 = [53, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40881 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 5 112 = [207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40882 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40883 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [237, 242] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 6 104 = [237, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40885 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [232, 246] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 6 112 = [232, 246] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40886 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [71, 85] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 6 112 = [71, 85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40887 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 9 84 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40888 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 9 84 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40889 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [232, 261] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 9 112 = [232, 261] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40890 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 9 112 = [71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40891 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [272, 274] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 10 84 = [272, 274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40892 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [111, 113] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 84 = [111, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40893 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [207, 281] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 10 112 = [207, 281] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40894 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [46, 120] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 112 = [46, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40909 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 10 21 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row40910 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 850 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 125 10 21 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row40965 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 849 → positive (val t A B rest) [202, 205, 206, 215, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 125 5 40 = [202, 205, 206, 215, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41039 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [835, 837, 839, 841, 843, 845, 847, 849] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 835) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 835) (rev := false) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 837) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 837) (rev := false) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 839) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 839) (rev := false) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 841) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 841) (rev := false) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 843) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 843) (rev := false) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 845) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 845) (rev := false) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 847) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 847) (rev := false) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 849) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 849) (rev := false) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)

theorem row41040 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [836, 838, 840, 842, 844, 846, 848, 850] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 836) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 836) (rev := true) (d := 13) (i := 114) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 838) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 838) (rev := true) (d := 13) (i := 98) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 840) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 840) (rev := true) (d := 13) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 842) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 842) (rev := true) (d := 13) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 844) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 844) (rev := true) (d := 13) (i := 50) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 846) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 846) (rev := true) (d := 13) (i := 34) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 848) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 848) (rev := true) (d := 13) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 850) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 850) (rev := true) (d := 13) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 13 2 from ⟨z,hi⟩)

theorem row41041 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 84 11 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41042 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 84 11 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41043 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 112 11 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41044 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 11 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41045 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 80 11 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41046 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [18] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 80 11 = [18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41047 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 20 11 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41048 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 20 11 = [12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41049 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [175, 177] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 48 11 = [175, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41050 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [14, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 48 11 = [14, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41051 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 68 11 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41052 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 68 11 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41053 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [173, 180] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 96 11 = [173, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41054 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 96 11 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41055 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 84 3 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41056 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 84 3 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41057 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [166, 195] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 112 3 = [166, 195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41058 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [5, 34] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 3 = [5, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41059 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 84 9 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41060 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 84 9 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41062 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 9 = [71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41063 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [272, 274] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 84 10 = [272, 274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41064 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [111, 113] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 84 10 = [111, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41065 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [207, 281] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 112 10 = [207, 281] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41066 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [46, 120] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 10 = [46, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41070 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [17, 19, 20] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 16 11 = [17, 19, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41071 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [162, 183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 104 3 = [162, 183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41072 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [1, 22, 29] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 104 3 = [1, 22, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41077 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 851 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 11 21 10 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41078 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 852 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 21 10 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41169 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 68 11 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41170 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 68 11 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41171 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [173, 176, 180] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 96 11 = [173, 176, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41172 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [12, 15, 19] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 96 11 = [12, 15, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41173 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [162, 183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 104 3 = [162, 183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41174 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [1, 22, 29] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 3 = [1, 22, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41175 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [202, 267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 42 17 = [202, 267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41176 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [41, 106, 107] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 42 17 = [41, 106, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41177 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [214, 237, 291] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 104 17 = [214, 237, 291] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41178 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [53, 76, 130] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 17 = [53, 76, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41179 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [174, 177, 179, 181] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 64 11 = [174, 177, 179, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41180 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [13, 16, 18, 20] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 64 11 = [13, 16, 18, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41185 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [182, 185, 189, 193, 197] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 68 3 = [182, 185, 189, 193, 197] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41186 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [21, 24, 28, 32, 36] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 68 3 = [21, 24, 28, 32, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41187 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [165, 168, 186, 194, 198] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 72 3 = [165, 168, 186, 194, 198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41188 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [4, 7, 25, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 72 3 = [4, 7, 25, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41197 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [252, 254, 257, 260, 263] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 68 9 = [252, 254, 257, 260, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41198 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [91, 93, 96, 99, 102] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 68 9 = [91, 93, 96, 99, 102] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41201 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 853 → positive (val t A B rest) [203, 204, 269, 270, 271] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 27 10 17 = [203, 204, 269, 270, 271] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41202 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [42, 43, 108, 109, 110] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 10 17 = [42, 43, 108, 109, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41204 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [51, 52, 126, 127, 128] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 34 17 = [51, 52, 126, 127, 128] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41212 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 854 → positive (val t A B rest) [2, 3, 21, 23, 28, 30, 31] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 40 3 = [2, 3, 21, 23, 28, 30, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41289 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 84 11 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41290 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 11 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41291 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 21 42 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41292 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 42 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41293 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [272] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 84 42 = [272] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41294 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [111] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 42 = [111] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41295 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [273] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 20 42 = [273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41296 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 20 42 = [112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41297 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [274] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 84 10 = [274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41298 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 10 = [113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41299 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 20 11 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41300 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 20 11 = [12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41301 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 68 11 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41302 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 68 11 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41303 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [176, 179] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 80 11 = [176, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41304 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [15, 18] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 80 11 = [15, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41305 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 84 3 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41306 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 3 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41307 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 21 10 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41309 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 5 42 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41310 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 5 42 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41311 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 21 34 = [212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41312 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 34 = [51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41313 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [214, 215] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 21 40 = [214, 215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41314 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [53, 54] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 21 40 = [53, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41315 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 84 9 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41316 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 9 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41317 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 17 42 = [267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41318 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [106, 107] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 17 42 = [106, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41320 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [114, 115] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 20 10 = [114, 115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41321 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [267, 277] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 68 42 = [267, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41322 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [106, 116] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 68 42 = [106, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41323 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [205, 278] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 80 42 = [205, 278] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41326 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [91, 136] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 34 = [91, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41328 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [21, 139] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 84 40 = [21, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41329 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 7 40 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41330 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 856 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41341 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 855 → positive (val t A B rest) [269, 270, 271] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 43 17 10 = [269, 270, 271] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41465 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 7 40 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41466 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41467 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [165, 166, 167] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 7 48 = [165, 166, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41468 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41469 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [175, 176, 177] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 11 48 = [175, 176, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41470 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [14, 15, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 11 48 = [14, 15, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41471 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 68 11 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41472 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 68 11 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41473 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 5 42 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41474 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 5 42 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41475 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [267, 272, 277] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 68 42 = [267, 272, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41476 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [106, 111, 116] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 68 42 = [106, 111, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41482 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [107, 112, 117, 118] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 4 42 = [107, 112, 117, 118] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41487 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [212, 213, 219, 220, 221] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 5 34 = [212, 213, 219, 220, 221] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41491 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [207, 208, 225, 226, 227] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 5 48 = [207, 208, 225, 226, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41492 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [46, 47, 64, 65, 66] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 5 48 = [46, 47, 64, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41497 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [237, 238, 242, 243, 244] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 6 40 = [237, 238, 242, 243, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41504 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [71, 72, 99, 100, 101] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 9 48 = [71, 72, 99, 100, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41511 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [252, 257, 287, 297, 307] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 68 34 = [252, 257, 287, 297, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41512 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [91, 96, 126, 136, 146] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 68 34 = [91, 96, 126, 136, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41515 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [182, 189, 290, 300, 311] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 68 40 = [182, 189, 290, 300, 311] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41522 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [12, 13, 15, 16, 18, 19, 20] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 64 11 = [12, 13, 15, 16, 18, 19, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41523 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 857 → positive (val t A B rest) [172, 173, 174, 178, 179, 180, 181] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 59 11 32 = [172, 173, 174, 178, 179, 180, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41534 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 858 → positive (val t A B rest) [51, 53, 55, 76, 78, 127, 130, 133] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 72 17 = [51, 53, 55, 76, 78, 127, 130, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41645 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 7 72 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41646 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41647 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [172, 173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 20 11 = [172, 173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41648 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 20 11 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41649 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [175, 176, 177] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 48 11 = [175, 176, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41650 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [14, 15, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 11 = [14, 15, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41651 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 21 10 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41652 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 21 10 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41653 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [212, 214, 216] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 21 72 = [212, 214, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41654 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [51, 53, 55] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 21 72 = [51, 53, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41656 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [17, 18, 19, 20] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 16 11 = [17, 18, 19, 20] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41662 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [22, 25, 29, 33, 37] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 3 72 = [22, 25, 29, 33, 37] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41671 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [232, 233, 260, 261, 262] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 48 9 = [232, 233, 260, 261, 262] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41672 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [71, 72, 99, 100, 101] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 9 = [71, 72, 99, 100, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41673 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [267, 268, 269, 270, 271] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 17 10 = [267, 268, 269, 270, 271] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41674 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [106, 107, 108, 109, 110] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 17 10 = [106, 107, 108, 109, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41677 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [207, 208, 280, 281, 282] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 48 10 = [207, 208, 280, 281, 282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41678 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 860 → positive (val t A B rest) [46, 47, 119, 120, 121] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 48 10 = [46, 47, 119, 120, 121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41693 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 859 → positive (val t A B rest) [205, 206, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 75 5 10 = [205, 206, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41765 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 7 72 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41766 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41767 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [163, 166, 169] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 7 80 = [163, 166, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41768 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41769 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [172, 176, 179] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 11 80 = [172, 176, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41770 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [11, 15, 18] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 11 80 = [11, 15, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41771 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [202, 267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 42 17 = [202, 267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41772 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [41, 106, 107] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 42 17 = [41, 106, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41773 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [205, 272, 278] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 42 80 = [205, 272, 278] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41774 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [44, 111, 117] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 42 80 = [44, 111, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41781 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [182, 185, 191, 195, 199] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 3 80 = [182, 185, 191, 195, 199] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41782 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [21, 24, 30, 34, 38] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 3 80 = [21, 24, 30, 34, 38] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41790 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [71, 73, 82, 85, 88] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 6 80 = [71, 73, 82, 85, 88] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41793 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [203, 204, 269, 270, 271] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 10 17 = [203, 204, 269, 270, 271] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41794 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [42, 43, 108, 109, 110] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 10 17 = [42, 43, 108, 109, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41795 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [207, 209, 274, 281, 284] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 10 80 = [207, 209, 274, 281, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41796 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [46, 48, 113, 120, 123] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 10 80 = [46, 48, 113, 120, 123] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41797 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 861 → positive (val t A B rest) [212, 213, 287, 288, 289] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 91 34 17 = [212, 213, 287, 288, 289] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41812 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 862 → positive (val t A B rest) [53, 54, 76, 77, 129, 130, 131] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 40 17 = [53, 54, 76, 77, 129, 130, 131] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41905 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41906 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41907 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 42 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41908 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 42 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41909 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [214] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 104 = [214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41910 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [53] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 104 = [53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41911 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [215] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 40 = [215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41912 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [54] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 40 = [54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41913 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [222] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 5 104 = [222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41914 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 5 104 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41915 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41916 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41917 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41918 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41919 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [166, 170] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 7 96 = [166, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41920 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41923 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 10 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41924 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 10 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41925 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 5 42 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41926 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 5 42 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41927 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 34 = [212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41928 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 34 = [51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41929 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [212, 216] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 21 72 = [212, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41930 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [51, 55] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 72 = [51, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41932 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [42, 56] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 21 96 = [42, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41936 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [76, 81] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 6 104 = [76, 81] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41937 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 17 42 = [267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41938 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [106, 107] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 17 42 = [106, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41939 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [272, 273] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 20 42 = [272, 273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41940 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [111, 112] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 20 42 = [111, 112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41942 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [76, 130] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 17 104 = [76, 130] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41943 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [183, 301] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 20 104 = [183, 301] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41944 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [22, 140] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 20 104 = [22, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41945 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [172, 173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 20 11 = [172, 173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41946 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 20 11 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41947 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [173, 176, 180] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 11 96 = [173, 176, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41948 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [12, 15, 19] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 11 96 = [12, 15, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row41965 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [269, 270, 271] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 17 10 = [269, 270, 271] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41983 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 863 → positive (val t A B rest) [207, 210, 226, 230] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 107 5 96 = [207, 210, 226, 230] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row41986 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 864 → positive (val t A B rest) [21, 23, 139, 141] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 20 40 = [21, 23, 139, 141] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42075 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 104 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42076 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42077 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 112 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42078 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42079 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [170] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 96 = [170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42080 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42081 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 11 112 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42082 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42083 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [195] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 3 112 = [195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42084 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [34] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 3 112 = [34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42085 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 40 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42086 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42089 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 72 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42090 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42091 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [163, 169] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 7 80 = [163, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42092 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 80 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42093 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [175, 177] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 11 48 = [175, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42094 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [14, 16] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 48 = [14, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42095 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [172, 179] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 11 80 = [172, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42096 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [11, 18] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 80 = [11, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42097 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [173, 180] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 11 96 = [173, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42098 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [12, 19] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 11 96 = [12, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42099 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 3 104 = [183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42100 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [22, 29] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 3 104 = [22, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42103 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [214, 222] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 5 104 = [214, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42104 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [53, 61] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 104 = [53, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42105 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 5 112 = [207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42106 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42107 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [237, 242] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 6 104 = [237, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42109 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [232, 246] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 6 112 = [232, 246] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42110 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [71, 85] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 6 112 = [71, 85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42111 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [232, 261] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 9 112 = [232, 261] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42112 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 9 112 = [71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42113 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [207, 281] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 10 112 = [207, 281] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42114 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [46, 120] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 10 112 = [46, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42123 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 5 42 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42124 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 5 42 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42125 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [215, 223, 224] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 5 40 = [215, 223, 224] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42171 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [205, 209, 272, 274, 278, 284] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 123 10 80 = [205, 209, 272, 274, 278, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42251 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [851, 853, 855, 857, 859, 861, 863, 865] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 851) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 851) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 853) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 853) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 855) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 857) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 859) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 861) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 863) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 865) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row42252 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [852, 854, 856, 858, 860, 862, 864, 866] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 852) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 852) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 854) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 854) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 856) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 858) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 860) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 862) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 864) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 866) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

theorem row42253 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 104 7 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42254 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 104 7 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42255 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 112 7 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42256 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 112 7 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42257 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [170] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 96 7 = [170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42258 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 96 7 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42259 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 40 7 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42260 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 40 7 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42262 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 48 7 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42263 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 72 7 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42264 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 72 7 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42265 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [163, 169] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 80 7 = [163, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42266 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 80 7 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42267 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [183, 190] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 104 3 = [183, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42269 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [176, 195] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 112 3 = [176, 195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42270 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [15, 34] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 112 3 = [15, 34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42271 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [214, 222] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 104 5 = [214, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42272 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [53, 61] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 104 5 = [53, 61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42273 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 112 5 = [207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42274 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 112 5 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42277 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [232, 246] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 112 6 = [232, 246] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42283 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [172, 182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 84 3 = [172, 182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42284 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [11, 21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 84 3 = [11, 21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42289 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 42 5 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42290 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 42 5 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42293 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [208, 225, 227] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 48 5 = [208, 225, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42315 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [212, 213, 219, 220, 221] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 34 5 = [212, 213, 219, 220, 221] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42319 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [205, 209, 220, 223, 229] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 80 5 = [205, 209, 220, 223, 229] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42327 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [203, 204, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 161 127 7 10 5 = [203, 204, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42381 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 104 7 = [162] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42382 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 7 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42383 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 42 21 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42384 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 42 21 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42385 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [214] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 104 21 = [214] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42386 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [53] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 21 = [53] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42387 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [215] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 40 21 = [215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42388 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [54] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 40 21 = [54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42389 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [222] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 104 5 = [222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42390 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 5 = [61] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42391 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 40 7 = [163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42392 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 40 7 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42393 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 72 7 = [165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42394 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 72 7 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42395 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [166, 170] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 96 7 = [166, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42396 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 7 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42399 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 10 21 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42400 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 10 21 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42402 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 42 5 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42403 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 34 21 = [212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42404 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 34 21 = [51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42406 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [51, 55] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 72 21 = [51, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42407 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [203, 217] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 96 21 = [203, 217] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42415 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [272, 273] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 161 111 23 42 20 = [272, 273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42416 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [111, 112] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 42 20 = [111, 112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42420 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [22, 140] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 20 = [22, 140] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42422 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 11 20 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42430 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [58, 59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 34 5 = [58, 59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42456 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [46, 49, 65, 69] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 96 5 = [46, 49, 65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42557 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 72 7 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42558 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 72 7 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42559 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [163, 166, 169] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 80 7 = [163, 166, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42560 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 80 7 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42561 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [172, 182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 84 3 = [172, 182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42562 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [11, 21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 84 3 = [11, 21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42563 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [202, 212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 21 34 = [202, 212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42564 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [41, 51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 21 34 = [41, 51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42565 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [252, 272, 297] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 84 34 = [252, 272, 297] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42566 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [91, 111, 136] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 84 34 = [91, 111, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42571 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [254, 274, 300, 303] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 84 2 = [254, 274, 300, 303] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42573 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [175, 178, 189, 193, 197] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 68 3 = [175, 178, 189, 193, 197] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42574 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [14, 17, 28, 32, 36] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 68 3 = [14, 17, 28, 32, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42579 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [205, 206, 219, 220, 221] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 5 34 = [205, 206, 219, 220, 221] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42580 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [44, 45, 58, 59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 5 34 = [44, 45, 58, 59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42587 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [232, 234, 243, 246, 249] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 80 6 = [232, 234, 243, 246, 249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42591 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 871 → positive (val t A B rest) [267, 268, 287, 288, 289] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 161 95 39 17 34 = [267, 268, 287, 288, 289] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42594 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 872 → positive (val t A B rest) [96, 106, 116, 126, 146] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 68 34 = [96, 106, 116, 126, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42677 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [165, 166, 167] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 7 48 = [165, 166, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42678 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42679 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [162, 165, 168] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 72 7 = [162, 165, 168] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42680 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 72 7 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42681 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [172, 173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 11 20 = [172, 173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42682 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 11 20 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42683 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [175, 176, 177] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 11 48 = [175, 176, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42684 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [14, 15, 16] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 11 48 = [14, 15, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42685 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 10 21 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42686 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 10 21 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42687 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [212, 214, 216] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 72 21 = [212, 214, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42688 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [51, 53, 55] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 72 21 = [51, 53, 55] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42693 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [213, 215, 217, 218] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 8 21 = [213, 215, 217, 218] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42699 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [207, 208, 225, 226, 227] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 5 48 = [207, 208, 225, 226, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42705 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [232, 233, 245, 246, 247] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 6 48 = [232, 233, 245, 246, 247] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42713 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [232, 233, 260, 261, 262] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 9 48 = [232, 233, 260, 261, 262] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42714 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [71, 72, 99, 100, 101] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 9 48 = [71, 72, 99, 100, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42719 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [207, 208, 280, 281, 282] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 10 48 = [207, 208, 280, 281, 282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42720 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [46, 47, 119, 120, 121] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 10 48 = [46, 47, 119, 120, 121] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42725 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [183, 186, 298, 301, 304] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 72 20 = [183, 186, 298, 301, 304] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42726 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [22, 25, 137, 140, 143] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 72 20 = [22, 25, 137, 140, 143] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42733 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [163, 164, 166, 167, 169, 170, 171] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 64 7 = [163, 164, 166, 167, 169, 170, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42734 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [2, 3, 5, 6, 8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 64 7 = [2, 3, 5, 6, 8, 9, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42737 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 873 → positive (val t A B rest) [182, 183, 184, 185, 186, 187, 188] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 161 79 55 3 20 = [182, 183, 184, 185, 186, 187, 188] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42744 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 874 → positive (val t A B rest) [41, 44, 45, 51, 52, 58, 59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 5 34 = [41, 44, 45, 51, 52, 58, 59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42857 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 40 7 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42858 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 40 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42859 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [165, 166, 167] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 48 7 = [165, 166, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42860 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 48 7 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42861 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 11 68 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42862 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 11 68 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42863 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [202, 205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 42 5 = [202, 205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42864 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [41, 44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 42 5 = [41, 44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42865 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [267, 272, 277] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 42 68 = [267, 272, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42866 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [106, 111, 116] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 42 68 = [106, 111, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42867 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [168, 169, 170, 171] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 32 7 = [168, 169, 170, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42869 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [268, 273, 278, 279] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 42 4 = [268, 273, 278, 279] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42871 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [269, 274, 280, 283] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 10 68 = [269, 274, 280, 283] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42873 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [182, 185, 189, 193, 197] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 3 68 = [182, 185, 189, 193, 197] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42875 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [212, 213, 219, 220, 221] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 34 5 = [212, 213, 219, 220, 221] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42876 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [51, 52, 58, 59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 34 5 = [51, 52, 58, 59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42879 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [207, 208, 225, 226, 227] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 48 5 = [207, 208, 225, 226, 227] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42880 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [46, 47, 64, 65, 66] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 48 5 = [46, 47, 64, 65, 66] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42893 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [252, 257, 287, 297, 307] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 34 68 = [252, 257, 287, 297, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42894 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [91, 96, 126, 136, 146] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 34 68 = [91, 96, 126, 136, 146] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42896 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 876 → positive (val t A B rest) [21, 28, 129, 139, 150] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 40 68 = [21, 28, 129, 139, 150] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42901 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [182, 183, 184, 189, 190, 191, 192] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 40 3 = [182, 183, 184, 189, 190, 191, 192] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42905 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 875 → positive (val t A B rest) [203, 204, 207, 208, 209, 210, 211] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 161 63 71 10 5 = [203, 204, 207, 208, 209, 210, 211] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42977 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 11 84 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42978 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 11 84 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42979 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [202] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 21 = [202] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42980 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 21 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42981 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [272] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 84 = [272] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42982 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [111] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 84 = [111] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42983 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [273] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 20 = [273] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42984 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 20 = [112] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42985 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [274] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 10 84 = [274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42986 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 10 84 = [113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42987 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 11 20 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42989 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 11 68 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42990 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42991 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [176, 179] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 11 80 = [176, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42992 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [15, 18] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 11 80 = [15, 18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42993 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 3 84 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42994 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42995 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 10 21 = [203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42996 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 10 21 = [42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42997 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [205, 206] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 5 = [205, 206] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42998 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [44, 45] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 5 = [44, 45] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42999 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 34 21 = [212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43000 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 34 21 = [51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43001 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [214, 215] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 40 21 = [214, 215] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43002 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [53, 54] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 40 21 = [53, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43003 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 9 84 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43004 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [91, 93] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 9 84 = [91, 93] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43005 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [267, 268] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 17 = [267, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43006 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [106, 107] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 17 = [106, 107] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43007 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [275, 276] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 10 20 = [275, 276] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43009 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [267, 277] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 68 = [267, 277] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43010 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [106, 116] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 68 = [106, 116] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43011 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [205, 278] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 42 80 = [205, 278] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43012 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [44, 117] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 42 80 = [44, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43013 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [252, 297] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 34 84 = [252, 297] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43014 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [91, 136] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 34 84 = [91, 136] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43016 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [21, 139] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 40 84 = [21, 139] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43017 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [162, 163, 164] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 40 7 = [162, 163, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43018 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 40 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43019 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [163, 166, 169] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 7 80 = [163, 166, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43020 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 878 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43055 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 877 → positive (val t A B rest) [207, 209, 281, 284] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 161 47 87 10 80 = [207, 209, 281, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43147 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [162, 166, 170] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 7 96 = [162, 166, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43148 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [1, 5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 7 96 = [1, 5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43149 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [172, 175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 11 68 = [172, 175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43150 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 11 68 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43151 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [173, 176, 180] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 11 96 = [173, 176, 180] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43152 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [12, 15, 19] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 11 96 = [12, 15, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43153 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [202, 212, 213] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 21 34 = [202, 212, 213] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43154 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [41, 51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 21 34 = [41, 51, 52] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43155 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [203, 214, 217] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 21 96 = [203, 214, 217] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43156 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [42, 53, 56] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 21 96 = [42, 53, 56] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43162 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [21, 24, 28, 32, 36] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 3 68 = [21, 24, 28, 32, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43163 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [183, 187, 190, 195, 200] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 3 96 = [183, 187, 190, 195, 200] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43165 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [205, 206, 219, 220, 221] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 5 34 = [205, 206, 219, 220, 221] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43166 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [44, 45, 58, 59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 5 34 = [44, 45, 58, 59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43167 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [207, 210, 222, 226, 230] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 5 96 = [207, 210, 222, 226, 230] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43168 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 880 → positive (val t A B rest) [46, 49, 61, 65, 69] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 5 96 = [46, 49, 61, 65, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43177 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [232, 235, 255, 261, 265] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 9 96 = [232, 235, 255, 261, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43179 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [267, 268, 287, 288, 289] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 17 34 = [267, 268, 287, 288, 289] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43189 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [267, 269, 272, 274, 277, 280, 283] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 10 68 = [267, 269, 272, 274, 277, 280, 283] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43191 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 879 → positive (val t A B rest) [203, 207, 210, 270, 275, 281, 285] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 161 31 103 10 96 = [203, 207, 210, 270, 275, 281, 285] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43287 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [166] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 7 112 = [166] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43288 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43289 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [172] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 84 = [172] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43290 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 84 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43291 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 112 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43292 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43293 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [179] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 80 = [179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43294 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [18] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 80 = [18] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43295 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [195] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 3 112 = [195] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43296 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [34] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 3 112 = [34] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43297 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [165, 167] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 7 48 = [165, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43298 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 48 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43299 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [163, 169] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 7 80 = [163, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43300 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 80 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43301 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [162, 170] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 7 96 = [162, 170] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43302 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43303 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [173, 174] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 20 = [173, 174] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43305 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [175, 177] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 48 = [175, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43306 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [14, 16] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 48 = [14, 16] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43307 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [175, 178] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 11 68 = [175, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43308 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 68 = [14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43311 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [182, 185] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 3 84 = [182, 185] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43312 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [21, 24] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 3 84 = [21, 24] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43315 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [207, 226] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 5 112 = [207, 226] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43316 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [46, 65] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 5 112 = [46, 65] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43317 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [232, 246] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 6 112 = [232, 246] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43319 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [252, 254] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 9 84 = [252, 254] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43321 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [232, 261] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 9 112 = [232, 261] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43322 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [71, 100] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 9 112 = [71, 100] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43323 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [272, 274] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 10 84 = [272, 274] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43324 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [111, 113] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 84 = [111, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43325 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [207, 281] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 10 112 = [207, 281] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43326 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [46, 120] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 112 = [46, 120] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43335 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [202, 203, 204] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 10 21 = [202, 203, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43336 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 882 → positive (val t A B rest) [41, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 21 = [41, 42, 43] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43363 (agree : Realizes G t 104096) (rest : Nat → Prop) :
    val t A B rest 881 → positive (val t A B rest) [205, 209, 278, 284] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 161 15 119 10 80 = [205, 209, 278, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43463 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [867, 869, 871, 873, 875, 877, 879, 881] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 867) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 869) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 871) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 871) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 873) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 873) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 875) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 875) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 877) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 877) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 879) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 879) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 881) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 881) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row43464 (agree : Realizes G t 104096) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [868, 870, 872, 874, 876, 878, 880, 882] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 104096 i j = true →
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
  · refine positive_of_mem (i := 868) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 870) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 872) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 872) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 874) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 874) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 876) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 876) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 878) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 878) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 880) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 880) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 882) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 882) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

end Section6Pilot.Attach104096
