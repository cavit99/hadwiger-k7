import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic104011
namespace Section6Pilot.Attach104011
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask104011 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[1, 14, 112], [1, 14, 48, 64], [1, 14, 80, 32], [1, 14, 16, 96], [1, 14, 16, 32, 64], [1, 22, 104], [1, 22, 40, 64], [1, 22, 72, 32], [1, 22, 8, 96], [1, 22, 8, 32, 64], [1, 6, 104, 16], [1, 6, 40, 80], [1, 6, 40, 16, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [1, 42, 84], [1, 42, 20, 64], [1, 10, 84, 32], [1, 10, 20, 96], [1, 10, 20, 32, 64], [1, 42, 68, 16], [1, 42, 4, 80], [1, 42, 4, 16, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [1, 50, 76], [1, 50, 12, 64], [1, 18, 76, 32], [1, 18, 12, 96], [1, 18, 12, 32, 64], [1, 34, 76, 16], [1, 34, 12, 80], [1, 34, 12, 16, 64], [1, 2, 76, 48], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 76, 16, 32], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [1, 50, 68, 8], [1, 50, 4, 72], [1, 50, 4, 8, 64], [1, 18, 68, 40], [1, 18, 4, 104], [1, 18, 4, 40, 64], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [1, 34, 84, 8], [1, 34, 20, 72], [1, 34, 20, 8, 64], [1, 2, 84, 40], [1, 2, 20, 104], [1, 2, 20, 40, 64], [1, 2, 84, 8, 32], [1, 2, 20, 72, 32], [1, 2, 20, 8, 96], [1, 2, 20, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 172 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,97,30⟩,⟨true,97,30⟩,⟨false,97,26⟩,⟨true,97,26⟩,⟨false,97,22⟩,⟨true,97,22⟩,⟨false,97,18⟩,⟨true,97,18⟩,⟨false,97,14⟩,⟨true,97,14⟩,⟨false,97,10⟩,⟨true,97,10⟩,⟨false,97,6⟩,⟨true,97,6⟩,⟨false,97,2⟩,⟨true,97,2⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,81,46⟩,⟨true,81,46⟩,⟨false,81,42⟩,⟨true,81,42⟩,⟨false,81,38⟩,⟨true,81,38⟩,⟨false,81,34⟩,⟨true,81,34⟩,⟨false,81,14⟩,⟨true,81,14⟩,⟨false,81,10⟩,⟨true,81,10⟩,⟨false,81,6⟩,⟨true,81,6⟩,⟨false,81,2⟩,⟨true,81,2⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,67,60⟩,⟨true,67,60⟩,⟨false,67,52⟩,⟨true,67,52⟩,⟨false,67,44⟩,⟨true,67,44⟩,⟨false,67,36⟩,⟨true,67,36⟩,⟨false,67,28⟩,⟨true,67,28⟩,⟨false,67,20⟩,⟨true,67,20⟩,⟨false,67,12⟩,⟨true,67,12⟩,⟨false,67,4⟩,⟨true,67,4⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,35,92⟩,⟨true,35,92⟩,⟨false,35,84⟩,⟨true,35,84⟩,⟨false,35,76⟩,⟨true,35,76⟩,⟨false,35,68⟩,⟨true,35,68⟩,⟨false,35,28⟩,⟨true,35,28⟩,⟨false,35,20⟩,⟨true,35,20⟩,⟨false,35,12⟩,⟨true,35,12⟩,⟨false,35,4⟩,⟨true,35,4⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-173]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 86, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row391 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 6 112 = [15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row396 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [92, 95] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 112 22 96 = [92, 95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row397 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [6, 9] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 22 96 = [6, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row404 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 112 42 80 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row405 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [21, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 42 80 = [21, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row412 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 173 → positive (val t A B rest) [122, 130] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 112 76 48 = [122, 130] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row413 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 174 → positive (val t A B rest) [36, 44] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 76 48 = [36, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row481 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 76 50 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row489 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 76 48 = [44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row493 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 72 50 = [52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row498 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [87, 131] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 86 125 114 12 112 = [87, 131] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row502 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [92, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 86 125 114 104 18 = [92, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row508 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 175 → positive (val t A B rest) [107, 147] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 86 125 114 84 34 = [107, 147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row509 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 176 → positive (val t A B rest) [21, 61] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 84 34 = [21, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row595 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 42 84 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row603 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 42 80 = [27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row604 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 86 123 116 34 84 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row605 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 34 84 = [61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row607 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [64] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 40 84 = [64] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row610 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [87, 116] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 86 123 116 10 112 = [87, 116] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row617 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 178 → positive (val t A B rest) [36, 51] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 50 68 = [36, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row620 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 177 → positive (val t A B rest) [92, 151] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 86 123 116 104 20 = [92, 151] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row708 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [92] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 121 118 104 22 = [92] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row709 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 104 22 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row714 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 121 118 96 22 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row730 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [122, 138] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 121 118 72 50 = [122, 138] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row738 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [107, 150] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 121 118 40 84 = [107, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row822 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [92] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 120 22 104 = [92] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row823 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 22 104 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row828 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 120 22 96 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row844 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [122, 138] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 120 50 72 = [122, 138] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row852 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [107, 150] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 120 84 40 = [107, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row937 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 84 42 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row939 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 20 42 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row945 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 80 42 = [27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row946 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 86 117 122 84 34 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row947 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 84 34 = [61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row952 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [87, 116] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 86 117 122 112 10 = [87, 116] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row959 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [36, 51] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 68 50 = [36, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row962 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [92, 151] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 86 117 122 20 104 = [92, 151] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1051 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 50 76 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1059 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [44] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 48 76 = [44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1063 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [52] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 50 72 = [52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1068 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [87, 131] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 86 115 124 112 12 = [87, 131] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1072 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [92, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 86 115 124 18 104 = [92, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1078 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [107, 147] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 86 115 124 34 84 = [107, 147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1079 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [21, 61] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 34 84 = [21, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1173 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 6 = [15] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1178 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [92, 95] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 86 113 126 96 22 = [92, 95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1179 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [6, 9] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 96 22 = [6, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1186 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 86 113 126 80 42 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1187 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [21, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 80 42 = [21, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1194 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [122, 130] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 86 113 126 48 76 = [122, 130] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1195 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [36, 44] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 48 76 = [36, 44] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1262 (agree : Realizes G t 104011) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [173, 175, 177, 179, 181, 183, 185, 187] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 104011 i j = true →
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
  · refine positive_of_mem (i := 173) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 173) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 175) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 175) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 177) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 177) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 179) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 181) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 183) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row1263 (agree : Realizes G t 104011) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [174, 176, 178, 180, 182, 184, 186, 188] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 104011 i j = true →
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
  · refine positive_of_mem (i := 174) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 174) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 176) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 176) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 178) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 178) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 180) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 182) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 184) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row4349 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 50 76 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4355 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 34 76 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4359 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [51] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 50 68 = [51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4447 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 112 14 = [1] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4449 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 48 14 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4457 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 112 10 = [30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4561 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 42 84 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4567 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [26] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 42 68 = [26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4571 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 34 84 = [61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4675 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 94 104 22 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4789 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 108 22 104 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4903 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 84 42 = [21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4909 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [26] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 68 42 = [26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4913 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [61] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 84 34 = [61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5017 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 14 112 = [1] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5027 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [30] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 10 112 = [30] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5029 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [45] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 12 112 = [45] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5131 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 76 50 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5137 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 76 34 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5141 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [51] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 68 50 = [51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5229 (agree : Realizes G t 104011) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [254, 256, 258, 260, 262, 264, 266, 268] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 104011 i j = true →
      (50 : Nat).testBit i.val ≠ (50 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (50 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)
theorem row7210 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [87, 88] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 50 14 48 = [87, 88] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7224 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [107, 147] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 50 84 34 = [107, 147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7300 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 86 123 54 96 22 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7316 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [107, 108] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 86 123 54 42 20 = [107, 108] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7418 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 58 84 34 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7426 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [87, 116] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 86 119 58 112 10 = [87, 116] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7536 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [92, 95] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 86 115 62 96 22 = [92, 95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7544 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 323 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 86 115 62 80 42 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7650 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [92, 95] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 86 63 114 22 96 = [92, 95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7658 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 86 63 114 42 80 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7760 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 59 118 34 84 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7768 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [87, 116] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 86 59 118 10 112 = [87, 116] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7870 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 86 55 122 22 96 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7886 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [107, 108] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 86 55 122 20 42 = [107, 108] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7992 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [87, 88] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 86 51 126 48 14 = [87, 88] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8006 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [107, 147] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 86 51 126 34 84 = [107, 147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8076 (agree : Realizes G t 104011) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [317, 319, 321, 323, 325, 327, 329, 331] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 104011 i j = true →
      (76 : Nat).testBit i.val ≠ (76 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (76 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 323) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 323) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)
theorem row16638 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [87, 101] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 86 127 7 112 6 = [87, 101] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16716 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 86 111 23 96 22 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16792 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [122, 127] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 86 95 39 76 34 = [122, 127] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16868 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mp hv
  have h : rows raw 86 79 55 76 50 = [122] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16876 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [130] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mp hv
  have h : rows raw 86 79 55 76 48 = [130] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16878 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [137] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mp hv
  have h : rows raw 86 79 55 68 50 = [137] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16958 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [107, 112] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 7) (i := 56) (by decide) (by rfl)).mp hv
  have h : rows raw 86 63 71 42 68 = [107, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16960 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [122, 137] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 7) (i := 56) (by decide) (by rfl)).mp hv
  have h : rows raw 86 63 71 50 68 = [122, 137] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17034 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 86 47 87 42 84 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17042 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 86 47 87 42 80 = [113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17044 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 86 47 87 34 84 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17126 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [92, 95] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 86 31 103 22 96 = [92, 95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17220 (agree : Realizes G t 104011) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [101] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 86 15 119 6 112 = [101] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17294 (agree : Realizes G t 104011) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [525, 527, 529, 531, 533, 535, 537, 539] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 104011 i j = true →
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
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 527) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 529) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 531) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 533) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 7) (i := 56) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 535) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 537) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 539) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 7) (i := 8) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)
#print axioms row391
#print axioms row396
#print axioms row397
#print axioms row404
#print axioms row405
#print axioms row412
#print axioms row413
#print axioms row481
#print axioms row489
#print axioms row493
#print axioms row498
#print axioms row502
#print axioms row508
#print axioms row509
#print axioms row595
#print axioms row603
#print axioms row604
#print axioms row605
#print axioms row607
#print axioms row610
#print axioms row617
#print axioms row620
#print axioms row708
#print axioms row709
#print axioms row714
#print axioms row730
#print axioms row738
#print axioms row822
#print axioms row823
#print axioms row828
#print axioms row844
#print axioms row852
#print axioms row937
#print axioms row939
#print axioms row945
#print axioms row946
#print axioms row947
#print axioms row952
#print axioms row959
#print axioms row962
#print axioms row1051
#print axioms row1059
#print axioms row1063
#print axioms row1068
#print axioms row1072
#print axioms row1078
#print axioms row1079
#print axioms row1173
#print axioms row1178
#print axioms row1179
#print axioms row1186
#print axioms row1187
#print axioms row1194
#print axioms row1195
#print axioms row1262
#print axioms row1263
#print axioms row4349
#print axioms row4355
#print axioms row4359
#print axioms row4447
#print axioms row4449
#print axioms row4457
#print axioms row4561
#print axioms row4567
#print axioms row4571
#print axioms row4675
#print axioms row4789
#print axioms row4903
#print axioms row4909
#print axioms row4913
#print axioms row5017
#print axioms row5027
#print axioms row5029
#print axioms row5131
#print axioms row5137
#print axioms row5141
#print axioms row5229
#print axioms row7210
#print axioms row7224
#print axioms row7300
#print axioms row7316
#print axioms row7418
#print axioms row7426
#print axioms row7536
#print axioms row7544
#print axioms row7650
#print axioms row7658
#print axioms row7760
#print axioms row7768
#print axioms row7870
#print axioms row7886
#print axioms row7992
#print axioms row8006
#print axioms row8076
#print axioms row16638
#print axioms row16716
#print axioms row16792
#print axioms row16868
#print axioms row16876
#print axioms row16878
#print axioms row16958
#print axioms row16960
#print axioms row17034
#print axioms row17042
#print axioms row17044
#print axioms row17126
#print axioms row17220
#print axioms row17294
#print axioms matched
end Section6Pilot.Attach104011
