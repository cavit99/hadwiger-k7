import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic106278
namespace Section6Pilot.Attach106278
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask106278 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 68, 48], [11, 4, 112], [11, 4, 48, 64], [11, 68, 16, 32], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [19, 68, 40], [19, 4, 104], [19, 4, 40, 64], [19, 68, 8, 32], [19, 4, 72, 32], [19, 4, 8, 96], [19, 4, 8, 32, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 18, 68, 32], [9, 18, 4, 96], [9, 18, 4, 32, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [1, 18, 68, 40], [1, 18, 4, 104], [1, 18, 4, 40, 64], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 146 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,100,27⟩,⟨true,100,27⟩,⟨false,100,25⟩,⟨true,100,25⟩,⟨false,100,19⟩,⟨true,100,19⟩,⟨false,100,17⟩,⟨true,100,17⟩,⟨false,100,11⟩,⟨true,100,11⟩,⟨false,100,9⟩,⟨true,100,9⟩,⟨false,100,3⟩,⟨true,100,3⟩,⟨false,100,1⟩,⟨true,100,1⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,70,57⟩,⟨true,70,57⟩,⟨false,70,49⟩,⟨true,70,49⟩,⟨false,70,41⟩,⟨true,70,41⟩,⟨false,70,33⟩,⟨true,70,33⟩,⟨false,70,25⟩,⟨true,70,25⟩,⟨false,70,17⟩,⟨true,70,17⟩,⟨false,70,9⟩,⟨true,70,9⟩,⟨false,70,1⟩,⟨true,70,1⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,38,89⟩,⟨true,38,89⟩,⟨false,38,81⟩,⟨true,38,81⟩,⟨false,38,73⟩,⟨true,38,73⟩,⟨false,38,65⟩,⟨true,38,65⟩,⟨false,38,25⟩,⟨true,38,25⟩,⟨false,38,17⟩,⟨true,38,17⟩,⟨false,38,9⟩,⟨true,38,9⟩,⟨false,38,1⟩,⟨true,38,1⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-147]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 73, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row347 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 112 11 112 = [75] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row348 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 11 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row349 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 112 11 80 = [78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row353 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 112 3 112 = [94] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row360 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 10 112 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row363 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [74, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 112 11 48 = [74, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row366 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row421 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [75, 105] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 73 125 114 9 112 = [75, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row422 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [2, 32] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 9 112 = [2, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row423 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [78, 108] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 73 125 114 9 80 = [78, 108] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row425 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [82, 129] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 73 125 114 104 18 = [82, 129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row426 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row427 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [85, 132] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 73 125 114 72 18 = [85, 132] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row497 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 73 123 116 11 112 = [75] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row498 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 11 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row499 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 73 123 116 11 80 = [78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row503 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 73 123 116 3 112 = [94] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row510 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 112 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row513 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [74, 76] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 73 123 116 11 48 = [74, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row522 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row605 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [75, 105] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 73 121 118 9 112 = [75, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row606 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [2, 32] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 9 112 = [2, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row607 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [78, 108] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 73 121 118 9 80 = [78, 108] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row609 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [82, 129] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 73 121 118 104 18 = [82, 129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row610 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row611 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [85, 132] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 73 121 118 72 18 = [85, 132] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row691 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 19 104 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row692 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row693 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 19 72 = [85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row694 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row699 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 17 104 = [122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row701 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [125] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 17 72 = [125] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row703 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 18 104 = [129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row709 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [75, 94] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 120 3 112 = [75, 94] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row710 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row765 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [75, 115] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 73 117 122 112 10 = [75, 115] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row766 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row769 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [82, 122] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 73 117 122 17 104 = [82, 122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row770 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row771 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [85, 125] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 73 117 122 17 72 = [85, 125] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row851 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 19 104 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row852 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row853 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 19 72 = [85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row854 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row859 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 17 104 = [122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row861 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [125] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 17 72 = [125] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row863 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 18 104 = [129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row873 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [75, 94] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 73 115 124 3 112 = [75, 94] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row874 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row937 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [75, 115] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 73 113 126 112 10 = [75, 115] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row938 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 162 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row941 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [82, 122] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 73 113 126 17 104 = [82, 122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row942 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 162 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row943 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [85, 125] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 73 113 126 17 72 = [85, 125] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1013 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [147, 149, 151, 153, 155, 157, 159, 161] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 147) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 149) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 151) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 153) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 155) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 157) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 159) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 161) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row1014 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [148, 150, 152, 154, 156, 158, 160, 162] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 148) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 150) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 152) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 154) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 156) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 158) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 160) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 162) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row1028 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 164 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 164) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 104 18 104 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1094 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 166 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1178 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 168 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 108 18 104 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1278 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 170 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 110 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1378 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 172 → positive (val t A B rest) [9, 16] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 3 104 = [9, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1438 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1542 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [9, 16] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 3 104 = [9, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1610 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 105 126 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1682 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [164, 166, 168, 170, 172, 174, 176, 178] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 106278 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 164) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 164) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 166) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 166) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 168) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 168) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 170) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 170) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 172) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 172) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 174) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 176) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 178) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)
theorem row4836 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 56 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4900 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4904 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5002 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5062 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5066 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [9, 56] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 104 18 = [9, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5146 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5224 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [2, 32] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 9 112 = [2, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5228 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5308 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5432 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [2, 32] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 9 112 = [2, 32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5436 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [9, 49] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 17 104 = [9, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5530 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [260, 262, 264, 266, 268, 270, 272, 274] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)
theorem row6106 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 50 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6174 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 54 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6230 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 58 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6236 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 58 19 40 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6322 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [2, 42] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 112 10 = [2, 42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6324 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [5, 45] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 80 10 = [5, 45] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6328 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 19 40 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6406 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 10 112 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6410 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 11 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6486 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [42] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 10 112 = [42] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6490 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 11 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6596 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6602 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 17 104 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6606 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 18 104 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6612 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6676 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6682 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 17 104 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6686 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 18 104 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6696 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6770 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [292, 294, 296, 298, 300, 302, 304, 306] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 294) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)
theorem row12142 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 104 19 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12143 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 19 72 19 = [85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12144 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 72 19 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12150 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 104 17 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12154 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 104 18 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12156 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [59] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 72 18 = [59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12164 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 112 3 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12221 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 27 112 11 = [75] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12222 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 112 11 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12223 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 73 119 27 80 11 = [78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12224 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 80 11 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12228 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 112 3 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12230 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 112 9 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12319 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [82, 85] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 73 95 51 72 19 = [82, 85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12320 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 72 19 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12322 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 72 17 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12324 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [56, 59] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 72 18 = [56, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12328 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12399 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [75, 78] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 73 87 59 80 11 = [75, 78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12400 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 59 80 11 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12404 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [32, 35] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 59 80 9 = [32, 35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12405 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 73 87 59 80 10 = [115, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12505 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [75, 78] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 73 63 83 11 80 = [75, 78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12506 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 83 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12508 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [32, 35] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 83 9 80 = [32, 35] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12509 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [115, 118] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 73 63 83 10 80 = [115, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12571 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [82, 85] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 73 55 91 19 72 = [82, 85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12572 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 19 72 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12574 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 17 72 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12576 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [56, 59] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 18 72 = [56, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12580 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 48 11 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12637 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 115 11 112 = [75] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12638 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 11 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12639 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [78] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 115 11 80 = [78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12640 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12644 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 3 112 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12646 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 9 112 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12707 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 73 23 123 19 72 = [85] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12708 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12714 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 17 104 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12718 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 18 104 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12720 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [59] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 18 72 = [59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12724 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12773 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [451, 453, 455, 457, 459, 461, 463, 465] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 19) (i := 108) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 19) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 19) (i := 76) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 19) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 19) (i := 44) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 19) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 19) (i := 12) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 19) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)
theorem row12774 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [452, 454, 456, 458, 460, 462, 464, 466] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)
theorem row13951 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [74, 76] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 11) (i := 116) (by decide) (by rfl)).mp hv
  have h : rows raw 73 127 11 48 11 = [74, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14015 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 73 111 27 104 19 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14023 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 73 111 27 104 17 = [122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14027 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 73 111 27 104 18 = [129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14113 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [75, 78] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 11) (i := 84) (by decide) (by rfl)).mp hv
  have h : rows raw 73 95 43 80 11 = [75, 78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14203 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [74, 75, 76] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 11) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 73 79 59 11 48 = [74, 75, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14307 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [74, 75, 76] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 11) (i := 52) (by decide) (by rfl)).mp hv
  have h : rows raw 73 63 75 48 11 = [74, 75, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14365 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [75, 78] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 11) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 73 47 91 11 80 = [75, 78] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14431 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 107 19 104 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14435 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [86] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 107 19 96 = [86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14439 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 107 17 104 = [122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14443 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [129] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 73 31 107 18 104 = [129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14499 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [75] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 73 15 123 11 112 = [75] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14505 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [94] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 73 15 123 3 112 = [94] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14507 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 73 15 123 9 112 = [105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14511 (agree : Realizes G t 106278) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [115] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 73 15 123 10 112 = [115] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14567 (agree : Realizes G t 106278) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [499, 501, 503, 505, 507, 509, 511, 513] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 106278 i j = true →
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
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 11) (i := 116) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 11) (i := 84) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 11) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 507) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 11) (i := 52) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 11) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)
#print axioms row347
#print axioms row348
#print axioms row349
#print axioms row353
#print axioms row360
#print axioms row363
#print axioms row366
#print axioms row421
#print axioms row422
#print axioms row423
#print axioms row425
#print axioms row426
#print axioms row427
#print axioms row497
#print axioms row498
#print axioms row499
#print axioms row503
#print axioms row510
#print axioms row513
#print axioms row522
#print axioms row605
#print axioms row606
#print axioms row607
#print axioms row609
#print axioms row610
#print axioms row611
#print axioms row691
#print axioms row692
#print axioms row693
#print axioms row694
#print axioms row699
#print axioms row701
#print axioms row703
#print axioms row709
#print axioms row710
#print axioms row765
#print axioms row766
#print axioms row769
#print axioms row770
#print axioms row771
#print axioms row851
#print axioms row852
#print axioms row853
#print axioms row854
#print axioms row859
#print axioms row861
#print axioms row863
#print axioms row873
#print axioms row874
#print axioms row937
#print axioms row938
#print axioms row941
#print axioms row942
#print axioms row943
#print axioms row1013
#print axioms row1014
#print axioms row1028
#print axioms row1094
#print axioms row1178
#print axioms row1278
#print axioms row1378
#print axioms row1438
#print axioms row1542
#print axioms row1610
#print axioms row1682
#print axioms row4836
#print axioms row4900
#print axioms row4904
#print axioms row5002
#print axioms row5062
#print axioms row5066
#print axioms row5146
#print axioms row5224
#print axioms row5228
#print axioms row5308
#print axioms row5432
#print axioms row5436
#print axioms row5530
#print axioms row6106
#print axioms row6174
#print axioms row6230
#print axioms row6236
#print axioms row6322
#print axioms row6324
#print axioms row6328
#print axioms row6406
#print axioms row6410
#print axioms row6486
#print axioms row6490
#print axioms row6596
#print axioms row6602
#print axioms row6606
#print axioms row6612
#print axioms row6676
#print axioms row6682
#print axioms row6686
#print axioms row6696
#print axioms row6770
#print axioms row12142
#print axioms row12143
#print axioms row12144
#print axioms row12150
#print axioms row12154
#print axioms row12156
#print axioms row12164
#print axioms row12221
#print axioms row12222
#print axioms row12223
#print axioms row12224
#print axioms row12228
#print axioms row12230
#print axioms row12319
#print axioms row12320
#print axioms row12322
#print axioms row12324
#print axioms row12328
#print axioms row12399
#print axioms row12400
#print axioms row12404
#print axioms row12405
#print axioms row12505
#print axioms row12506
#print axioms row12508
#print axioms row12509
#print axioms row12571
#print axioms row12572
#print axioms row12574
#print axioms row12576
#print axioms row12580
#print axioms row12637
#print axioms row12638
#print axioms row12639
#print axioms row12640
#print axioms row12644
#print axioms row12646
#print axioms row12707
#print axioms row12708
#print axioms row12714
#print axioms row12718
#print axioms row12720
#print axioms row12724
#print axioms row12773
#print axioms row12774
#print axioms row13951
#print axioms row14015
#print axioms row14023
#print axioms row14027
#print axioms row14113
#print axioms row14203
#print axioms row14307
#print axioms row14365
#print axioms row14431
#print axioms row14435
#print axioms row14439
#print axioms row14443
#print axioms row14499
#print axioms row14505
#print axioms row14507
#print axioms row14511
#print axioms row14567
#print axioms matched
end Section6Pilot.Attach106278
