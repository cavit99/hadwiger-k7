import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic245707
namespace Section6Pilot.Attach245707
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask245707 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[1, 14, 112], [1, 14, 48, 64], [1, 14, 80, 32], [1, 14, 16, 96], [1, 14, 16, 32, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 56 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,97,30⟩,⟨true,97,30⟩,⟨false,97,26⟩,⟨true,97,26⟩,⟨false,97,22⟩,⟨true,97,22⟩,⟨false,97,18⟩,⟨true,97,18⟩,⟨false,97,14⟩,⟨true,97,14⟩,⟨false,97,10⟩,⟨true,97,10⟩,⟨false,97,6⟩,⟨true,97,6⟩,⟨false,97,2⟩,⟨true,97,2⟩,⟨false,81,46⟩,⟨true,81,46⟩,⟨false,81,42⟩,⟨true,81,42⟩,⟨false,81,38⟩,⟨true,81,38⟩,⟨false,81,34⟩,⟨true,81,34⟩,⟨false,81,14⟩,⟨true,81,14⟩,⟨false,81,10⟩,⟨true,81,10⟩,⟨false,81,6⟩,⟨true,81,6⟩,⟨false,81,2⟩,⟨true,81,2⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,67,60⟩,⟨true,67,60⟩,⟨false,67,52⟩,⟨true,67,52⟩,⟨false,67,44⟩,⟨true,67,44⟩,⟨false,67,36⟩,⟨true,67,36⟩,⟨false,67,28⟩,⟨true,67,28⟩,⟨false,67,20⟩,⟨true,67,20⟩,⟨false,67,12⟩,⟨true,67,12⟩,⟨false,67,4⟩,⟨true,67,4⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,35,92⟩,⟨true,35,92⟩,⟨false,35,84⟩,⟨true,35,84⟩,⟨false,35,76⟩,⟨true,35,76⟩,⟨false,35,68⟩,⟨true,35,68⟩,⟨false,35,28⟩,⟨true,35,28⟩,⟨false,35,20⟩,⟨true,35,20⟩,⟨false,35,12⟩,⟨true,35,12⟩,⟨false,35,4⟩,⟨true,35,4⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-57]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 28, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row133 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 14 48 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row134 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 14 80 = [31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row135 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 14 80 = [3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row136 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 14 96 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row137 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 14 96 = [4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row138 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 6 112 = [35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row139 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [7] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 6 112 = [7] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row142 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 6 96 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row144 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 10 112 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row145 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 10 112 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row148 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 10 80 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row150 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 10 96 = [44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row152 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 12 112 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row155 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 58 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 12 48 = [19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row156 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 12 80 = [48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row158 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 57 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 112 12 96 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row170 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 59 → positive (val t A B rest) [29, 46] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 59) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 28 125 114 12 112 = [29, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row171 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 60 → positive (val t A B rest) [1, 18] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 60) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 12 112 = [1, 18] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row173 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 60 → positive (val t A B rest) [2, 19] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 60) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 12 48 = [2, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row174 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 59 → positive (val t A B rest) [31, 48] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 59) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 28 125 114 12 80 = [31, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row175 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 60 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 60) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 12 80 = [3, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row176 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 59 → positive (val t A B rest) [32, 49] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 59) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 28 125 114 12 96 = [32, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row177 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 60 → positive (val t A B rest) [4, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 60) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 12 96 = [4, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row198 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 61 → positive (val t A B rest) [29, 41] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 61) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 28 123 116 10 112 = [29, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row199 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 62 → positive (val t A B rest) [1, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 62) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 112 = [1, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row200 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 61 → positive (val t A B rest) [30, 42] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 61) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 28 123 116 10 48 = [30, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row201 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 62 → positive (val t A B rest) [2, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 62) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 48 = [2, 14] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row202 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 61 → positive (val t A B rest) [31, 43] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 61) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 28 123 116 10 80 = [31, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row203 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 62 → positive (val t A B rest) [3, 15] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 62) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 80 = [3, 15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row204 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 61 → positive (val t A B rest) [32, 44] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 61) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 28 123 116 10 96 = [32, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row205 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 62 → positive (val t A B rest) [4, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 62) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 96 = [4, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row226 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 63 → positive (val t A B rest) [29, 35] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 63) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 28 121 118 112 6 = [29, 35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row227 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 64 → positive (val t A B rest) [1, 7] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 64) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 112 6 = [1, 7] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row230 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 63 → positive (val t A B rest) [31, 38] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 63) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 28 121 118 80 6 = [31, 38] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row231 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 64 → positive (val t A B rest) [3, 10] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 64) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 80 6 = [3, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row232 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 63 → positive (val t A B rest) [32, 39] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 63) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 28 121 118 96 6 = [32, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row233 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 64 → positive (val t A B rest) [4, 11] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 64) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 96 6 = [4, 11] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row264 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 65 → positive (val t A B rest) [29, 35] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 65) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 28 119 120 6 112 = [29, 35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row265 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 66 → positive (val t A B rest) [1, 7] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 66) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 6 112 = [1, 7] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row268 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 65 → positive (val t A B rest) [31, 38] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 65) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 28 119 120 6 80 = [31, 38] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row269 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 66 → positive (val t A B rest) [3, 10] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 66) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 6 80 = [3, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row270 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 65 → positive (val t A B rest) [32, 39] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 65) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 28 119 120 6 96 = [32, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row271 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 66 → positive (val t A B rest) [4, 11] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 66) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 6 96 = [4, 11] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row302 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 67 → positive (val t A B rest) [29, 41] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 67) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 28 117 122 112 10 = [29, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row303 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 68 → positive (val t A B rest) [1, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 68) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 112 10 = [1, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row304 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 67 → positive (val t A B rest) [30, 42] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 67) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 28 117 122 48 10 = [30, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row305 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 68 → positive (val t A B rest) [2, 14] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 68) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 48 10 = [2, 14] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row306 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 67 → positive (val t A B rest) [31, 43] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 67) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 28 117 122 80 10 = [31, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row307 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 68 → positive (val t A B rest) [3, 15] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 68) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 80 10 = [3, 15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row308 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 67 → positive (val t A B rest) [32, 44] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 67) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 28 117 122 96 10 = [32, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row309 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 68 → positive (val t A B rest) [4, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 68) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 96 10 = [4, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row330 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [29, 46] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 28 115 124 112 12 = [29, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row331 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [1, 18] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 112 12 = [1, 18] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row333 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [2, 19] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 48 12 = [2, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row334 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [31, 48] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 28 115 124 80 12 = [31, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row335 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [3, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 80 12 = [3, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row336 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [32, 49] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 28 115 124 96 12 = [32, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row337 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [4, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 96 12 = [4, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row361 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 48 14 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row362 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 80 14 = [31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row363 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 80 14 = [3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row364 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 96 14 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row365 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 96 14 = [4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row366 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 112 6 = [35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row367 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [7] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 6 = [7] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row370 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 96 6 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row372 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 112 10 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row373 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 10 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row376 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 80 10 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row378 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 96 10 = [44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row380 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 112 12 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row383 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 48 12 = [19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row384 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 80 12 = [48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row386 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 113 126 96 12 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row398 (agree : Realizes G t 245707) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [57, 59, 61, 63, 65, 67, 69, 71] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245707 i j = true →
      (14 : Nat).testBit i.val ≠ (14 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (14 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 57) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 57) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 59) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 59) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 61) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 61) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 63) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 63) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 65) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 65) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 67) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 67) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 69) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 71) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row399 (agree : Realizes G t 245707) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [58, 60, 62, 64, 66, 68, 70, 72] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245707 i j = true →
      (14 : Nat).testBit i.val ≠ (14 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (14 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 58) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 58) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 60) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 60) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 62) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 62) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 64) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 64) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 66) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 66) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 68) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 68) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 70) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 72) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row3300 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 48 14 = [30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3302 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 80 14 = [31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3303 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 80 14 = [3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3304 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 96 14 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3305 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 96 14 = [4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3306 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 112 6 = [35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3309 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 80 6 = [10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3312 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 112 10 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3313 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 112 10 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3314 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 48 10 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3317 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 80 10 = [15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3319 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 96 10 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3320 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 28 127 14 112 12 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3327 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 96 12 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3338 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [29, 32] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 28 111 30 96 14 = [29, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3339 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [1, 4] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 96 14 = [1, 4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3342 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [35, 39] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 28 111 30 96 6 = [35, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3343 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [7, 11] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 96 6 = [7, 11] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3344 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [41, 44] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 28 111 30 96 10 = [41, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3345 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 96 10 = [13, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3346 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 28 111 30 96 12 = [46, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3347 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [18, 21] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 96 12 = [18, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3366 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [29, 31] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 28 95 46 80 14 = [29, 31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3367 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 80 14 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3370 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [35, 38] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 28 95 46 80 6 = [35, 38] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3371 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [7, 10] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 80 6 = [7, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3372 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [41, 43] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 28 95 46 80 10 = [41, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3373 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 80 10 = [13, 15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3374 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [46, 48] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 28 95 46 80 12 = [46, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3375 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [18, 20] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 80 12 = [18, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3394 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [29, 30] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 28 79 62 14 48 = [29, 30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3395 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [1, 2] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 62 14 48 = [1, 2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3398 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [41, 42] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 28 79 62 10 48 = [41, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3399 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 62 10 48 = [13, 14] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3400 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 28 79 62 12 48 = [46, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3432 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [29, 30] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 28 63 78 48 14 = [29, 30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3433 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [1, 2] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 78 48 14 = [1, 2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3436 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [41, 42] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 28 63 78 48 10 = [41, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3437 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [13, 14] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 78 48 10 = [13, 14] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3438 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [46, 47] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 28 63 78 48 12 = [46, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3470 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [29, 31] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 28 47 94 14 80 = [29, 31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3471 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 14 80 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3474 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [35, 38] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 28 47 94 6 80 = [35, 38] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3475 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [7, 10] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 6 80 = [7, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3476 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [41, 43] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 28 47 94 10 80 = [41, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3477 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [13, 15] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 10 80 = [13, 15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3478 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [46, 48] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 28 47 94 12 80 = [46, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3479 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [18, 20] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 12 80 = [18, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3498 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [29, 32] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 28 31 110 14 96 = [29, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3499 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [1, 4] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 14 96 = [1, 4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3502 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [35, 39] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 28 31 110 6 96 = [35, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3503 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [7, 11] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 6 96 = [7, 11] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3504 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [41, 44] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 28 31 110 10 96 = [41, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3505 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [13, 16] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 10 96 = [13, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3506 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [46, 49] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 28 31 110 12 96 = [46, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3507 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [18, 21] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 12 96 = [18, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3528 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 14 48 = [30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3530 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 14 80 = [31] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3531 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [3] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 14 80 = [3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3532 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 14 96 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3533 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [4] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 14 96 = [4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3534 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [35] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 6 112 = [35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3537 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [10] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 6 80 = [10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3540 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 10 112 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3541 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 10 112 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3542 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 10 48 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3545 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 10 80 = [15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3547 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 10 96 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3548 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 28 15 126 12 112 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3555 (agree : Realizes G t 245707) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 12 96 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3566 (agree : Realizes G t 245707) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [265, 267, 269, 271, 273, 275, 277, 279] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 245707 i j = true →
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
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)
theorem row3567 (agree : Realizes G t 245707) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [266, 268, 270, 272, 274, 276, 278, 280] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 245707 i j = true →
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
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)
#print axioms row133
#print axioms row134
#print axioms row135
#print axioms row136
#print axioms row137
#print axioms row138
#print axioms row139
#print axioms row142
#print axioms row144
#print axioms row145
#print axioms row148
#print axioms row150
#print axioms row152
#print axioms row155
#print axioms row156
#print axioms row158
#print axioms row170
#print axioms row171
#print axioms row173
#print axioms row174
#print axioms row175
#print axioms row176
#print axioms row177
#print axioms row198
#print axioms row199
#print axioms row200
#print axioms row201
#print axioms row202
#print axioms row203
#print axioms row204
#print axioms row205
#print axioms row226
#print axioms row227
#print axioms row230
#print axioms row231
#print axioms row232
#print axioms row233
#print axioms row264
#print axioms row265
#print axioms row268
#print axioms row269
#print axioms row270
#print axioms row271
#print axioms row302
#print axioms row303
#print axioms row304
#print axioms row305
#print axioms row306
#print axioms row307
#print axioms row308
#print axioms row309
#print axioms row330
#print axioms row331
#print axioms row333
#print axioms row334
#print axioms row335
#print axioms row336
#print axioms row337
#print axioms row361
#print axioms row362
#print axioms row363
#print axioms row364
#print axioms row365
#print axioms row366
#print axioms row367
#print axioms row370
#print axioms row372
#print axioms row373
#print axioms row376
#print axioms row378
#print axioms row380
#print axioms row383
#print axioms row384
#print axioms row386
#print axioms row398
#print axioms row399
#print axioms row3300
#print axioms row3302
#print axioms row3303
#print axioms row3304
#print axioms row3305
#print axioms row3306
#print axioms row3309
#print axioms row3312
#print axioms row3313
#print axioms row3314
#print axioms row3317
#print axioms row3319
#print axioms row3320
#print axioms row3327
#print axioms row3338
#print axioms row3339
#print axioms row3342
#print axioms row3343
#print axioms row3344
#print axioms row3345
#print axioms row3346
#print axioms row3347
#print axioms row3366
#print axioms row3367
#print axioms row3370
#print axioms row3371
#print axioms row3372
#print axioms row3373
#print axioms row3374
#print axioms row3375
#print axioms row3394
#print axioms row3395
#print axioms row3398
#print axioms row3399
#print axioms row3400
#print axioms row3432
#print axioms row3433
#print axioms row3436
#print axioms row3437
#print axioms row3438
#print axioms row3470
#print axioms row3471
#print axioms row3474
#print axioms row3475
#print axioms row3476
#print axioms row3477
#print axioms row3478
#print axioms row3479
#print axioms row3498
#print axioms row3499
#print axioms row3502
#print axioms row3503
#print axioms row3504
#print axioms row3505
#print axioms row3506
#print axioms row3507
#print axioms row3528
#print axioms row3530
#print axioms row3531
#print axioms row3532
#print axioms row3533
#print axioms row3534
#print axioms row3537
#print axioms row3540
#print axioms row3541
#print axioms row3542
#print axioms row3545
#print axioms row3547
#print axioms row3548
#print axioms row3555
#print axioms row3566
#print axioms row3567
#print axioms matched
end Section6Pilot.Attach245707
