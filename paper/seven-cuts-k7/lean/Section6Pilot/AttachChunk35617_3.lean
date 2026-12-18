import Section6Pilot.AttachBase35617
namespace Section6Pilot.Attach35617
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask35617 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
theorem row43580 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [48, 58] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 33 70 = [48, 58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43581 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [238, 249] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 187 47 87 40 70 = [238, 249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43584 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 866 → positive (val t A B rest) [76, 77] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 41 18 = [76, 77] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43585 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [265, 268] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 187 47 87 9 82 = [265, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43591 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [265, 337] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 187 47 87 36 82 = [265, 337] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43593 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 865 → positive (val t A B rest) [201, 341] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 187 47 87 40 82 = [201, 341] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43754 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [79, 90] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 9 100 = [79, 90] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43759 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [266, 338] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 18 100 = [266, 338] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43761 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [188, 189, 190] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 10 37 = [188, 189, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43762 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43763 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [198, 199, 200] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 18 37 = [198, 199, 200] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43764 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 18 37 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43765 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [225, 228, 231] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 9 70 = [225, 228, 231] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43767 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 17 70 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43768 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 868 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 17 70 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43779 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [245, 249, 253, 257] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 1 70 = [245, 249, 253, 257] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43783 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 867 → positive (val t A B rest) [263, 269, 273, 281, 285] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 187 31 103 9 68 = [263, 269, 273, 281, 285] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43931 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [192, 218] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 5 112 = [192, 218] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43934 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [42, 68] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 6 112 = [42, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43941 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [192, 309] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 10 112 = [192, 309] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43942 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [5, 122] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 112 = [5, 122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43943 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [188, 189, 190] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 10 37 = [188, 189, 190] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43944 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 10 37 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43945 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [198, 201, 204] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 5 82 = [198, 201, 204] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43946 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 870 → positive (val t A B rest) [11, 14, 17] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 5 82 = [11, 14, 17] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43949 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 6 49 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43951 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [262, 265, 268] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 9 82 = [262, 265, 268] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43955 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [289, 290, 291] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 10 49 = [289, 290, 291] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43993 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [263, 269, 273, 281, 285] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 9 68 = [263, 269, 273, 281, 285] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44011 (agree : Realizes G t 35617) (rest : Nat → Prop) :
    val t A B rest 869 → positive (val t A B rest) [188, 191, 194, 208, 212, 216, 220] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 187 15 119 5 66 = [188, 191, 194, 208, 212, 216, 220] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44131 (agree : Realizes G t 35617) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [855, 857, 859, 861, 863, 865, 867, 869] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35617 i j = true →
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
  · refine positive_of_mem (i := 855) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 855) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 857) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 857) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 859) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 859) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 861) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 861) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 863) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 863) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 865) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 865) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 867) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 867) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 869) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 869) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row44132 (agree : Realizes G t 35617) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [856, 858, 860, 862, 864, 866, 868, 870] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35617 i j = true →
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
  · refine positive_of_mem (i := 856) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 856) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 858) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 858) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 860) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 860) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 862) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 862) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 864) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 864) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 866) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 866) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 868) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 868) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 870) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 870) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

end Section6Pilot.Attach35617
