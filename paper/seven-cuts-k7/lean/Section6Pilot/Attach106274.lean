import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic106274
namespace Section6Pilot.Attach106274
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask106274 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[11, 68, 48], [11, 4, 112], [11, 4, 48, 64], [11, 68, 16, 32], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [19, 68, 40], [19, 4, 104], [19, 4, 40, 64], [19, 68, 8, 32], [19, 4, 72, 32], [19, 4, 8, 96], [19, 4, 8, 32, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 6, 112], [9, 6, 48, 64], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [17, 6, 104], [17, 6, 40, 64], [17, 6, 72, 32], [17, 6, 8, 96], [17, 6, 8, 32, 64], [1, 6, 104, 16], [1, 6, 40, 80], [1, 6, 40, 16, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [9, 18, 68, 32], [9, 18, 4, 96], [9, 18, 4, 32, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [1, 18, 68, 40], [1, 18, 4, 104], [1, 18, 4, 40, 64], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 186 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,100,27⟩,⟨true,100,27⟩,⟨false,100,25⟩,⟨true,100,25⟩,⟨false,100,19⟩,⟨true,100,19⟩,⟨false,100,17⟩,⟨true,100,17⟩,⟨false,100,11⟩,⟨true,100,11⟩,⟨false,100,9⟩,⟨true,100,9⟩,⟨false,100,3⟩,⟨true,100,3⟩,⟨false,100,1⟩,⟨true,100,1⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,81,46⟩,⟨true,81,46⟩,⟨false,81,42⟩,⟨true,81,42⟩,⟨false,81,38⟩,⟨true,81,38⟩,⟨false,81,34⟩,⟨true,81,34⟩,⟨false,81,14⟩,⟨true,81,14⟩,⟨false,81,10⟩,⟨true,81,10⟩,⟨false,81,6⟩,⟨true,81,6⟩,⟨false,81,2⟩,⟨true,81,2⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,70,57⟩,⟨true,70,57⟩,⟨false,70,49⟩,⟨true,70,49⟩,⟨false,70,41⟩,⟨true,70,41⟩,⟨false,70,33⟩,⟨true,70,33⟩,⟨false,70,25⟩,⟨true,70,25⟩,⟨false,70,17⟩,⟨true,70,17⟩,⟨false,70,9⟩,⟨true,70,9⟩,⟨false,70,1⟩,⟨true,70,1⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,38,89⟩,⟨true,38,89⟩,⟨false,38,81⟩,⟨true,38,81⟩,⟨false,38,73⟩,⟨true,38,73⟩,⟨false,38,65⟩,⟨true,38,65⟩,⟨false,38,25⟩,⟨true,38,25⟩,⟨false,38,17⟩,⟨true,38,17⟩,⟨false,38,9⟩,⟨true,38,9⟩,⟨false,38,1⟩,⟨true,38,1⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-187]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 93, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row453 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 112 11 112 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row454 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 11 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row462 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 10 112 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row468 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row476 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 9 112 = [28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row544 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row549 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 93 125 114 9 112 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row550 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 9 112 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row621 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 93 123 116 11 112 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row622 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 11 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row630 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 10 112 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row642 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row648 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 9 112 = [28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row736 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row751 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 93 121 118 9 112 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row752 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 9 112 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row873 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 93 119 120 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row874 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row887 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [95, 114] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 93 119 120 3 112 = [95, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row888 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row898 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 17 104 = [33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row983 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [95, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 93 117 122 112 10 = [95, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row984 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [2, 62] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 112 10 = [2, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row992 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 17 104 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1071 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 93 115 124 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1072 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1089 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [95, 114] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 93 115 124 3 112 = [95, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1090 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [2, 21] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 3 112 = [2, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1096 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 17 104 = [33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1161 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [95, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 93 113 126 112 10 = [95, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1162 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [2, 62] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 10 = [2, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1174 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 17 104 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1257 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [187, 189, 191, 193, 195, 197, 199, 201] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 195) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 197) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 199) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row1258 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [188, 190, 192, 194, 196, 198, 200, 202] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row1259 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 104 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1268 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 104 18 104 = [76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1357 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [102, 126, 162] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 93 125 106 17 104 = [102, 126, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1358 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 17 104 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1427 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 93 123 108 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1436 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 108 18 104 = [76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1559 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [102, 126, 162] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 93 121 110 17 104 = [102, 126, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1560 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 110 17 104 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1693 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [102, 109] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 93 111 120 3 104 = [102, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1694 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [9, 16] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 3 104 = [9, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1789 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [102, 169] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 93 109 122 104 18 = [102, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1790 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1895 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [102, 109] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 93 107 124 3 104 = [102, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1896 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [9, 16] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 3 104 = [9, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1967 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [102, 169] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 93 105 126 104 18 = [102, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1968 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 105 126 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2063 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [203, 205, 207, 209, 211, 213, 215, 217] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 106274 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)
theorem row2064 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [204, 206, 208, 210, 212, 214, 216, 218] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)
theorem row3646 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 81) (i := 46) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 81 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3654 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 81 46 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 81) (i := 46) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 81 104 17 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3728 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 81) (i := 42) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 85 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3746 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [9, 33, 69] := by
  intro hv
  have hr : Selector.realizes t B A 81 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 81) (i := 42) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 85 104 17 = [9, 33, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3828 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 81) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 89 19 72 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3836 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 81 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 81) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 89 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3936 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 81) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 93 19 72 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3946 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 81 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 81) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 93 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4022 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 81) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 113 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4034 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 260 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 81 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 81) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 113 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4130 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 81) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 117 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4148 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 81 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 81) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 117 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4236 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 81) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 121 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4240 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 81 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 81) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 121 19 96 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4384 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 81) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 83 125 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4388 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [13] := by
  intro hv
  have hr : Selector.realizes t B A 81 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 81) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 83 125 19 96 = [13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4478 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [252, 254, 256, 258, 260, 262, 264, 266] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 81, ∀ j ∉ Joint.decode 81, Census.bit 106274 i j = true →
      (40 : Nat).testBit i.val ≠ (40 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 81) :=
    ⟨by decide,fun i => (40 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 81).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 81 →
      (univ \ Joint.decode 81).min' (by decide) ∈ J →
      ∃ i ∈ ([46, 42, 38, 34, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 81) (i := 46) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 46 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 81) (i := 42) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 81) (i := 38) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 81) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 260) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 260) (rev := true) (d := 81) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 81) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 81) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 81) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 81 2 from ⟨z,hi⟩)
theorem row5308 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 73 54 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 73) (i := 54) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 73 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5396 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 73 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 73) (i := 50) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 77 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5482 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 73 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 73) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 89 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5590 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 73 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 73) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 93 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5686 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 73 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 73) (i := 22) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 105 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5796 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 73 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 73) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 109 11 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5894 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 73 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 73) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 121 11 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6042 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 73 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 73) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 75 125 11 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6132 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [284, 286, 288, 290, 292, 294, 296, 298] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 73, ∀ j ∉ Joint.decode 73, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 73) (i := 54) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 54 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 286) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 73) (i := 50) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 288) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 73) (i := 38) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 290) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 73) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 73) (i := 22) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 294) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 73) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 73) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 73) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 73 2 from ⟨z,hi⟩)
theorem row7757 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 56 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7845 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [102, 169] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 93 125 58 104 18 = [102, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7941 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 93 123 60 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8015 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [102, 169] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 93 121 62 104 18 = [102, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8159 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 93 63 120 9 112 = [121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8243 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 93 61 122 9 112 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8361 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 93 59 124 9 112 = [121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8455 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 93 57 126 9 112 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8591 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [331, 333, 335, 337, 339, 341, 343, 345] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)
theorem row9328 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 364 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 50 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9412 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 366 → positive (val t A B rest) [9, 76] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 54 104 18 = [9, 76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9514 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 368 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 58 19 40 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9622 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 370 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 19 40 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9704 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9716 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9798 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9816 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9944 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9952 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 18 104 = [76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10052 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10060 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [76] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 18 104 = [76] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10160 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [364, 366, 368, 370, 372, 374, 376, 378] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 364) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 364) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 366) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 366) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 368) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 368) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 370) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 370) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)
theorem row10162 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 49 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10244 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 53 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10312 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 57 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10442 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [2, 28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 61 112 9 = [2, 28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10534 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 113 9 112 = [28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10636 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [28, 52] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 117 9 112 = [28, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10732 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 121 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10854 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 125 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10952 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [380, 382, 384, 386, 388, 390, 392, 394] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)
theorem row15485 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 25) (i := 102) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 25 112 9 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15491 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [102, 126, 162] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 25) (i := 102) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 25 104 17 = [102, 126, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15569 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [95, 121, 145] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 25) (i := 98) (by decide) (by rfl)).mp hv
  have h : rows raw 93 123 29 112 9 = [95, 121, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15575 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [102, 126, 162] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 25) (i := 98) (by decide) (by rfl)).mp hv
  have h : rows raw 93 123 29 104 17 = [102, 126, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15633 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 25) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 93 95 57 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15635 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [101, 102, 103] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 25) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 93 95 57 19 40 = [101, 102, 103] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15771 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 25) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 93 91 61 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15773 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [101, 102, 103] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 25) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 93 91 61 19 40 = [101, 102, 103] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15849 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 25) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 93 63 89 11 80 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15851 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [102, 105] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 25) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 93 63 89 19 72 = [102, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15951 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 25) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 93 59 93 11 80 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15955 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [102, 105] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 25) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 93 59 93 19 72 = [102, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16063 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 25) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 121 11 112 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16071 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 25) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 121 19 72 = [105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16197 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 25) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 93 27 125 11 112 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16205 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 25) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 93 27 125 19 72 = [105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16317 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [491, 493, 495, 497, 499, 501, 503, 505] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 25) (i := 102) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 25) (i := 98) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 25) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 25) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 25) (i := 38) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 25) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 25) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 25) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)
theorem row17873 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 19 104 19 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17874 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 104 19 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17876 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 72 19 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17886 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [8, 10] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 19 40 19 = [8, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17965 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 93 119 27 80 11 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17966 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 80 11 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17976 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 48 11 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17984 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 27 96 19 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18076 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 72 19 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18079 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 93 95 51 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18080 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 51 11 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18173 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 93 87 59 80 11 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18174 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 59 80 11 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18182 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 59 19 40 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18313 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 93 63 83 11 80 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18314 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 83 11 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18318 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 83 40 19 = [8, 9, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18392 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 19 72 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18395 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 93 55 91 48 11 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18396 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 91 48 11 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18481 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 115 11 80 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18482 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 11 80 = [5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18492 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 11 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18494 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 115 19 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18567 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 93 23 123 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18568 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 19 104 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18570 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [12] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 19 72 = [12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18580 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [8, 10] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 123 19 40 = [8, 10] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18677 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [539, 541, 543, 545, 547, 549, 551, 553] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 539) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 19) (i := 108) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 541) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 19) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 543) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 19) (i := 76) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 545) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 19) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 547) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 19) (i := 44) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 19) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 19) (i := 12) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 19) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)
theorem row18678 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [540, 542, 544, 546, 548, 550, 552, 554] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 540) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 19) (i := 108) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 542) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 19) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 19) (i := 76) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 19) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 19) (i := 44) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 19) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 19) (i := 12) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 19) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)
theorem row20235 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 11) (i := 116) (by decide) (by rfl)).mp hv
  have h : rows raw 93 127 11 80 11 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20339 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [101, 103] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mp hv
  have h : rows raw 93 111 27 40 19 = [101, 103] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20435 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 591 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 11) (i := 84) (by decide) (by rfl)).mp hv
  have h : rows raw 93 95 43 80 11 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20539 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 593 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 11) (i := 68) (by decide) (by rfl)).mp hv
  have h : rows raw 93 79 59 11 48 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20677 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 595 → positive (val t A B rest) [94, 95, 96] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 11) (i := 52) (by decide) (by rfl)).mp hv
  have h : rows raw 93 63 75 48 11 = [94, 95, 96] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20751 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [95, 98] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 11) (i := 36) (by decide) (by rfl)).mp hv
  have h : rows raw 93 47 91 11 80 = [95, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20839 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 107 19 104 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20843 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [106] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 107 19 96 = [106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20847 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mp hv
  have h : rows raw 93 31 107 18 104 = [169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20927 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 93 15 123 11 112 = [95] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20933 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [114] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 93 15 123 3 112 = [114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20935 (agree : Realizes G t 106274) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [155] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mp hv
  have h : rows raw 93 15 123 10 112 = [155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21037 (agree : Realizes G t 106274) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [587, 589, 591, 593, 595, 597, 599, 601] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 106274 i j = true →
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
  · refine positive_of_mem (i := 587) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 11) (i := 116) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 589) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 11) (i := 100) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 591) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 11) (i := 84) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 593) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 11) (i := 68) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 595) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 11) (i := 52) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 597) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 11) (i := 36) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 599) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 11) (i := 20) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 601) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 11) (i := 4) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)
#print axioms row453
#print axioms row454
#print axioms row462
#print axioms row468
#print axioms row476
#print axioms row544
#print axioms row549
#print axioms row550
#print axioms row621
#print axioms row622
#print axioms row630
#print axioms row642
#print axioms row648
#print axioms row736
#print axioms row751
#print axioms row752
#print axioms row873
#print axioms row874
#print axioms row887
#print axioms row888
#print axioms row898
#print axioms row983
#print axioms row984
#print axioms row992
#print axioms row1071
#print axioms row1072
#print axioms row1089
#print axioms row1090
#print axioms row1096
#print axioms row1161
#print axioms row1162
#print axioms row1174
#print axioms row1257
#print axioms row1258
#print axioms row1259
#print axioms row1268
#print axioms row1357
#print axioms row1358
#print axioms row1427
#print axioms row1436
#print axioms row1559
#print axioms row1560
#print axioms row1693
#print axioms row1694
#print axioms row1789
#print axioms row1790
#print axioms row1895
#print axioms row1896
#print axioms row1967
#print axioms row1968
#print axioms row2063
#print axioms row2064
#print axioms row3646
#print axioms row3654
#print axioms row3728
#print axioms row3746
#print axioms row3828
#print axioms row3836
#print axioms row3936
#print axioms row3946
#print axioms row4022
#print axioms row4034
#print axioms row4130
#print axioms row4148
#print axioms row4236
#print axioms row4240
#print axioms row4384
#print axioms row4388
#print axioms row4478
#print axioms row5308
#print axioms row5396
#print axioms row5482
#print axioms row5590
#print axioms row5686
#print axioms row5796
#print axioms row5894
#print axioms row6042
#print axioms row6132
#print axioms row7757
#print axioms row7845
#print axioms row7941
#print axioms row8015
#print axioms row8159
#print axioms row8243
#print axioms row8361
#print axioms row8455
#print axioms row8591
#print axioms row9328
#print axioms row9412
#print axioms row9514
#print axioms row9622
#print axioms row9704
#print axioms row9716
#print axioms row9798
#print axioms row9816
#print axioms row9944
#print axioms row9952
#print axioms row10052
#print axioms row10060
#print axioms row10160
#print axioms row10162
#print axioms row10244
#print axioms row10312
#print axioms row10442
#print axioms row10534
#print axioms row10636
#print axioms row10732
#print axioms row10854
#print axioms row10952
#print axioms row15485
#print axioms row15491
#print axioms row15569
#print axioms row15575
#print axioms row15633
#print axioms row15635
#print axioms row15771
#print axioms row15773
#print axioms row15849
#print axioms row15851
#print axioms row15951
#print axioms row15955
#print axioms row16063
#print axioms row16071
#print axioms row16197
#print axioms row16205
#print axioms row16317
#print axioms row17873
#print axioms row17874
#print axioms row17876
#print axioms row17886
#print axioms row17965
#print axioms row17966
#print axioms row17976
#print axioms row17984
#print axioms row18076
#print axioms row18079
#print axioms row18080
#print axioms row18173
#print axioms row18174
#print axioms row18182
#print axioms row18313
#print axioms row18314
#print axioms row18318
#print axioms row18392
#print axioms row18395
#print axioms row18396
#print axioms row18481
#print axioms row18482
#print axioms row18492
#print axioms row18494
#print axioms row18567
#print axioms row18568
#print axioms row18570
#print axioms row18580
#print axioms row18677
#print axioms row18678
#print axioms row20235
#print axioms row20339
#print axioms row20435
#print axioms row20539
#print axioms row20677
#print axioms row20751
#print axioms row20839
#print axioms row20843
#print axioms row20847
#print axioms row20927
#print axioms row20933
#print axioms row20935
#print axioms row21037
#print axioms matched
end Section6Pilot.Attach106274
