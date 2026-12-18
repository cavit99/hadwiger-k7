import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic112470
namespace Section6Pilot.Attach112470
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask112470 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[3, 76, 48], [3, 12, 112], [3, 12, 48, 64], [3, 76, 16, 32], [3, 12, 80, 32], [3, 12, 16, 96], [3, 12, 16, 32, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [9, 50, 68], [9, 50, 4, 64], [9, 18, 68, 32], [9, 18, 4, 96], [9, 18, 4, 32, 64], [9, 34, 68, 16], [9, 34, 4, 80], [9, 34, 4, 16, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [1, 50, 76], [1, 50, 12, 64], [1, 18, 76, 32], [1, 18, 12, 96], [1, 18, 12, 32, 64], [1, 34, 76, 16], [1, 34, 12, 80], [1, 34, 12, 16, 64], [1, 2, 76, 48], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 76, 16, 32], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [1, 50, 68, 8], [1, 50, 4, 72], [1, 50, 4, 8, 64], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 130 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,100,27⟩,⟨true,100,27⟩,⟨false,100,25⟩,⟨true,100,25⟩,⟨false,100,19⟩,⟨true,100,19⟩,⟨false,100,17⟩,⟨true,100,17⟩,⟨false,100,11⟩,⟨true,100,11⟩,⟨false,100,9⟩,⟨true,100,9⟩,⟨false,100,3⟩,⟨true,100,3⟩,⟨false,100,1⟩,⟨true,100,1⟩,⟨false,97,30⟩,⟨true,97,30⟩,⟨false,97,26⟩,⟨true,97,26⟩,⟨false,97,22⟩,⟨true,97,22⟩,⟨false,97,18⟩,⟨true,97,18⟩,⟨false,97,14⟩,⟨true,97,14⟩,⟨false,97,10⟩,⟨true,97,10⟩,⟨false,97,6⟩,⟨true,97,6⟩,⟨false,97,2⟩,⟨true,97,2⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,81,46⟩,⟨true,81,46⟩,⟨false,81,42⟩,⟨true,81,42⟩,⟨false,81,38⟩,⟨true,81,38⟩,⟨false,81,34⟩,⟨true,81,34⟩,⟨false,81,14⟩,⟨true,81,14⟩,⟨false,81,10⟩,⟨true,81,10⟩,⟨false,81,6⟩,⟨true,81,6⟩,⟨false,81,2⟩,⟨true,81,2⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,70,57⟩,⟨true,70,57⟩,⟨false,70,49⟩,⟨true,70,49⟩,⟨false,70,41⟩,⟨true,70,41⟩,⟨false,70,33⟩,⟨true,70,33⟩,⟨false,70,25⟩,⟨true,70,25⟩,⟨false,70,17⟩,⟨true,70,17⟩,⟨false,70,9⟩,⟨true,70,9⟩,⟨false,70,1⟩,⟨true,70,1⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,67,60⟩,⟨true,67,60⟩,⟨false,67,52⟩,⟨true,67,52⟩,⟨false,67,44⟩,⟨true,67,44⟩,⟨false,67,36⟩,⟨true,67,36⟩,⟨false,67,28⟩,⟨true,67,28⟩,⟨false,67,20⟩,⟨true,67,20⟩,⟨false,67,12⟩,⟨true,67,12⟩,⟨false,67,4⟩,⟨true,67,4⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,38,89⟩,⟨true,38,89⟩,⟨false,38,81⟩,⟨true,38,81⟩,⟨false,38,73⟩,⟨true,38,73⟩,⟨false,38,65⟩,⟨true,38,65⟩,⟨false,38,25⟩,⟨true,38,25⟩,⟨false,38,17⟩,⟨true,38,17⟩,⟨false,38,9⟩,⟨true,38,9⟩,⟨false,38,1⟩,⟨true,38,1⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,35,92⟩,⟨true,35,92⟩,⟨false,35,84⟩,⟨true,35,84⟩,⟨false,35,76⟩,⟨true,35,76⟩,⟨false,35,68⟩,⟨true,35,68⟩,⟨false,35,28⟩,⟨true,35,28⟩,⟨false,35,20⟩,⟨true,35,20⟩,⟨false,35,12⟩,⟨true,35,12⟩,⟨false,35,4⟩,⟨true,35,4⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-131]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 65, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row334 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 132 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 132) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row396 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 134 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 134) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 72 50 = [48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row492 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 136 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 136) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row570 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 138 → positive (val t A B rest) [32, 48] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 72 50 = [32, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row644 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 140 → positive (val t A B rest) [32, 48] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 50 72 = [32, 48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row700 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 142 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row754 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 144 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 50 72 = [48] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row842 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 146 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row888 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [132, 134, 136, 138, 140, 142, 144, 146] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112470 i j = true →
      (12 : Nat).testBit i.val ≠ (12 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (12 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 132) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 132) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 134) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 134) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 136) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 136) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 138) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 138) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 140) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 140) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 142) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 142) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 144) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 144) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 146) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 146) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row891 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 147 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 100 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row892 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 148 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 100 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row955 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 149 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 102 76 34 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row956 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 150 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 102 76 34 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1024 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 108 50 76 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1026 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 108 50 12 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1029 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 151 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 108 34 76 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1030 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 152 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 108 34 76 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1108 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 110 112 12 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1109 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 153 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 65 117 110 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1110 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 154 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 110 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1174 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 116 12 112 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1179 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 155 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 65 111 116 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1180 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 156 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 116 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1254 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 76 50 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1256 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 12 50 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1259 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 157 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 109 118 76 34 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1260 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 158 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 76 34 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1359 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 159 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 103 124 34 76 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1360 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 160 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 124 34 76 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1419 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 161 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 101 126 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1420 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 162 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 101 126 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1465 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [147, 149, 151, 153, 155, 157, 159, 161] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 112470 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 147) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 147) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 149) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 149) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 151) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 151) (rev := false) (d := 100) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 153) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 153) (rev := false) (d := 100) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 155) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 155) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 157) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 157) (rev := false) (d := 100) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 159) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 159) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 161) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 161) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)
theorem row1466 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [148, 150, 152, 154, 156, 158, 160, 162] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 112470 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 148) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 148) (rev := true) (d := 100) (i := 27) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 150) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 150) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 152) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 152) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 154) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 154) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 156) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 156) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 158) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 158) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 160) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 160) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 162) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 162) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)
theorem row2039 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 179 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 84 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2040 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 180 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 84 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2103 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 86 76 18 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2104 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 86 76 18 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2172 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 92 50 76 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2175 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 92 18 76 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2255 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 117 94 112 12 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2257 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 117 94 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2258 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 94 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2321 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 116 12 112 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2327 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 116 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2328 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 116 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2402 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 118 76 50 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2405 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 93 118 76 18 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2507 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 87 124 18 76 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2508 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 18 76 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2567 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 85 126 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2568 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2613 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [179, 181, 183, 185, 187, 189, 191, 193] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 112470 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 179) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 179) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 181) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 183) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)
theorem row2614 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [180, 182, 184, 186, 188, 190, 192, 194] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 112470 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 180) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 180) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 182) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 184) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)
theorem row3187 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 76 50 12 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3189 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 76 18 76 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3192 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 34 76 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3259 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 78 112 12 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3261 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 78 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3262 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3309 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 65 111 92 34 76 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3310 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 34 76 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3379 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 109 94 76 18 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3380 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 94 76 18 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3449 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 108 18 76 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3450 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 108 18 76 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3519 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 65 93 110 76 34 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3520 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 76 34 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3601 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 79 124 12 112 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3607 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 79 124 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3608 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3671 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 77 126 12 50 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3673 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 77 126 76 18 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3676 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 76 34 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3755 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [211, 213, 215, 217, 219, 221, 223, 225] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 112470 i j = true →
      (50 : Nat).testBit i.val ≠ (50 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (50 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)
theorem row3756 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [212, 214, 216, 218, 220, 222, 224, 226] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 112470 i j = true →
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
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)
theorem row4363 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 70) (i := 57) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 70 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4364 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 70) (i := 57) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 70 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4418 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 70) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 78 50 76 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4421 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 70) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 78 18 76 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4485 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 70) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 65 111 86 76 18 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4486 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 70) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 86 76 18 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4569 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 70) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 103 94 34 76 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4570 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 70) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 94 34 76 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4627 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 70) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 102 76 34 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4628 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 70) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 102 76 34 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4711 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 70) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 65 87 110 18 76 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4712 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 70) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 110 18 76 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4772 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [32] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 70) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 118 76 50 = [32] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4775 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 70) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 79 118 76 18 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4887 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 70) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 71 126 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4888 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 70) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 71 126 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4931 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [243, 245, 247, 249, 251, 253, 255, 257] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 112470 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 70) (i := 57) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 70) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 70) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 70) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 70) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 70) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 70) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 70) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)
theorem row4932 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [244, 246, 248, 250, 252, 254, 256, 258] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 112470 i j = true →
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
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 70) (i := 57) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 70) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 70) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 70) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 70) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 70) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 70) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 70) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)
theorem row6075 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 56 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6076 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 56 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6135 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 58 12 50 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6136 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 12 50 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6137 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 293 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 58 76 18 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6156 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 294 → positive (val t A B rest) [17, 47] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 68 50 = [17, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6199 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 65 123 60 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6200 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 50 12 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6201 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 295 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 65 123 60 112 12 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6202 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 296 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 112 12 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6275 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 121 62 112 12 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6276 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 298 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 112 12 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6277 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 297 → positive (val t A B rest) [97, 113] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 121 62 72 50 = [97, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6345 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 120 12 112 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6346 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 300 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 12 112 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6347 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 299 → positive (val t A B rest) [97, 113] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 120 50 72 = [97, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6425 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 65 61 122 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6426 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 12 50 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6427 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 301 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 65 61 122 12 112 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6428 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 302 → positive (val t A B rest) [2, 41] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 12 112 = [2, 41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6491 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 59 124 50 12 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6492 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 50 12 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6493 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 303 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 59 124 18 76 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6528 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 304 → positive (val t A B rest) [17, 47] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 50 68 = [17, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6597 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 305 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 57 126 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6598 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 306 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6651 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [291, 293, 295, 297, 299, 301, 303, 305] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112470 i j = true →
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
  · refine positive_of_mem (i := 291) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 293) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 293) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 295) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 295) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 297) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 297) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 299) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 299) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 301) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 301) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 303) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 303) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 305) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 305) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)
theorem row6652 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [292, 294, 296, 298, 300, 302, 304, 306] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112470 i j = true →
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
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 294) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 294) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 296) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 296) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 298) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 298) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 300) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 300) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 302) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 302) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 304) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 304) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 306) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 306) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)
theorem row6653 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 52 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6654 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 76 48 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6713 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 54 12 50 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6714 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 12 50 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6777 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 60 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6778 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 60 50 12 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6851 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 117 62 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6852 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6917 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 116 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6918 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6993 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 61 118 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6994 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 12 50 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7061 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 55 124 50 12 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7062 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 50 12 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7139 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 53 126 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7140 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [1, 32, 40] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 48 76 = [1, 32, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7183 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [307, 309, 311, 313, 315, 317, 319, 321] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 112470 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)
theorem row7184 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [308, 310, 312, 314, 316, 318, 320, 322] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 112470 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 52) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 52).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 52 →
      (univ \ Joint.decode 52).min' (by decide) ∈ J →
      ∃ i ∈ ([75, 73, 67, 65, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)
theorem row8285 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 44 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8345 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 357 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 46 76 34 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8403 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 359 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 65 111 60 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8481 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 361 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 109 62 76 34 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8547 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 363 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 44) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 108 34 76 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8625 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 365 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 65 61 110 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8701 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 367 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 47 124 34 76 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8785 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 369 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 45 126 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8845 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [355, 357, 359, 361, 363, 365, 367, 369] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 112470 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 357) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 357) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 359) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 359) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 361) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 361) (rev := false) (d := 44) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 363) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 363) (rev := false) (d := 44) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 365) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 365) (rev := false) (d := 44) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 367) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 367) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 369) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 369) (rev := false) (d := 44) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)
theorem row9421 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 38) (i := 89) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 38 76 34 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9473 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 38) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 46 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9475 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 389 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 38) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 46 112 12 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9547 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 391 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 38) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 65 111 54 76 34 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9609 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 393 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 38) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 103 62 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9671 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 395 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 38) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 102 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9747 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 397 → positive (val t A B rest) [102] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 38) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 65 55 110 34 76 = [102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9827 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 38) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 47 118 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9829 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 399 → positive (val t A B rest) [67, 106] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 38) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 47 118 12 112 = [67, 106] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9931 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 401 → positive (val t A B rest) [97, 102] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 38) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 39 126 34 76 = [97, 102] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9977 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [387, 389, 391, 393, 395, 397, 399, 401] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 112470 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 38) (i := 89) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 389) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 389) (rev := false) (d := 38) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 391) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 391) (rev := false) (d := 38) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 393) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 393) (rev := false) (d := 38) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 395) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 395) (rev := false) (d := 38) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 397) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 397) (rev := false) (d := 38) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 399) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 399) (rev := false) (d := 38) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 401) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 401) (rev := false) (d := 38) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)
theorem row11059 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 28) (i := 99) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 28 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11119 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 65 125 30 76 18 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11177 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 28) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 60 76 48 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11253 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 28) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 93 62 76 18 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11319 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [99] := by
  intro hv
  have hr : Selector.realizes t A B 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 28) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 92 18 76 = [99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11399 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [66, 97, 105] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 61 94 48 76 = [66, 97, 105] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11475 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 65 31 124 18 76 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11559 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 29 126 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11619 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [435, 437, 439, 441, 443, 445, 447, 449] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 112470 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 28) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 28).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 28 →
      (univ \ Joint.decode 28).min' (by decide) ∈ J →
      ∃ i ∈ ([99, 97, 67, 65, 35, 33, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 28) (i := 99) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 28) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 28) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 28) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 1 from ⟨z,hi⟩)
theorem row12195 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 22) (i := 105) (by decide) (by rfl)).mp hv
  have h : rows raw 65 127 22 76 18 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12196 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 22) (i := 105) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 22 76 18 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12247 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 22) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 65 119 30 50 12 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12248 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 22) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 30 50 12 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12317 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 22) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 65 95 54 12 50 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12318 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 22) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 54 12 50 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12383 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 22) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 65 87 62 68 50 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12384 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 22) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 62 68 50 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12445 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [82, 97, 112] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 22) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 65 63 86 50 68 = [82, 97, 112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12446 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [17, 32, 47] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 22) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 86 50 68 = [17, 32, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12517 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [98] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 22) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 65 55 94 50 12 = [98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12518 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 22) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 94 50 12 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12601 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [97, 98] := by
  intro hv
  have hr : Selector.realizes t A B 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 65 31 118 12 50 = [97, 98] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12602 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 118 12 50 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12705 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [97, 99] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 65 23 126 18 76 = [97, 99] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12706 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 126 18 76 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12751 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [467, 469, 471, 473, 475, 477, 479, 481] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 112470 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 22) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 22).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 22 →
      (univ \ Joint.decode 22).min' (by decide) ∈ J →
      ∃ i ∈ ([105, 97, 73, 65, 41, 33, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 22) (i := 105) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 22) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 22) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 22) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 22) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 22) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 22) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 22) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 1 from ⟨z,hi⟩)
theorem row12752 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [468, 470, 472, 474, 476, 478, 480, 482] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 112470 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 22) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 22).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 22 →
      (univ \ Joint.decode 22).min' (by decide) ∈ J →
      ∃ i ∈ ([105, 97, 73, 65, 41, 33, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 22) (i := 105) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 22) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 22) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 22) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 22) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 22) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 22) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 22) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 1 from ⟨z,hi⟩)
theorem row13834 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 50 12 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13894 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 76 18 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13960 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 76 34 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14028 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 62 12 50 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14094 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [33] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 78 50 12 = [33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14160 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [32, 37] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 34 76 = [32, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14238 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [32, 34] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 18 76 = [32, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14332 (agree : Realizes G t 112470) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [32, 33] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 12 50 = [32, 33] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14412 (agree : Realizes G t 112470) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [516, 518, 520, 522, 524, 526, 528, 530] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 112470 i j = true →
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
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 526) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 528) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 530) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)
#print axioms row334
#print axioms row396
#print axioms row492
#print axioms row570
#print axioms row644
#print axioms row700
#print axioms row754
#print axioms row842
#print axioms row888
#print axioms row891
#print axioms row892
#print axioms row955
#print axioms row956
#print axioms row1024
#print axioms row1026
#print axioms row1029
#print axioms row1030
#print axioms row1108
#print axioms row1109
#print axioms row1110
#print axioms row1174
#print axioms row1179
#print axioms row1180
#print axioms row1254
#print axioms row1256
#print axioms row1259
#print axioms row1260
#print axioms row1359
#print axioms row1360
#print axioms row1419
#print axioms row1420
#print axioms row1465
#print axioms row1466
#print axioms row2039
#print axioms row2040
#print axioms row2103
#print axioms row2104
#print axioms row2172
#print axioms row2175
#print axioms row2255
#print axioms row2257
#print axioms row2258
#print axioms row2321
#print axioms row2327
#print axioms row2328
#print axioms row2402
#print axioms row2405
#print axioms row2507
#print axioms row2508
#print axioms row2567
#print axioms row2568
#print axioms row2613
#print axioms row2614
#print axioms row3187
#print axioms row3189
#print axioms row3192
#print axioms row3259
#print axioms row3261
#print axioms row3262
#print axioms row3309
#print axioms row3310
#print axioms row3379
#print axioms row3380
#print axioms row3449
#print axioms row3450
#print axioms row3519
#print axioms row3520
#print axioms row3601
#print axioms row3607
#print axioms row3608
#print axioms row3671
#print axioms row3673
#print axioms row3676
#print axioms row3755
#print axioms row3756
#print axioms row4363
#print axioms row4364
#print axioms row4418
#print axioms row4421
#print axioms row4485
#print axioms row4486
#print axioms row4569
#print axioms row4570
#print axioms row4627
#print axioms row4628
#print axioms row4711
#print axioms row4712
#print axioms row4772
#print axioms row4775
#print axioms row4887
#print axioms row4888
#print axioms row4931
#print axioms row4932
#print axioms row6075
#print axioms row6076
#print axioms row6135
#print axioms row6136
#print axioms row6137
#print axioms row6156
#print axioms row6199
#print axioms row6200
#print axioms row6201
#print axioms row6202
#print axioms row6275
#print axioms row6276
#print axioms row6277
#print axioms row6345
#print axioms row6346
#print axioms row6347
#print axioms row6425
#print axioms row6426
#print axioms row6427
#print axioms row6428
#print axioms row6491
#print axioms row6492
#print axioms row6493
#print axioms row6528
#print axioms row6597
#print axioms row6598
#print axioms row6651
#print axioms row6652
#print axioms row6653
#print axioms row6654
#print axioms row6713
#print axioms row6714
#print axioms row6777
#print axioms row6778
#print axioms row6851
#print axioms row6852
#print axioms row6917
#print axioms row6918
#print axioms row6993
#print axioms row6994
#print axioms row7061
#print axioms row7062
#print axioms row7139
#print axioms row7140
#print axioms row7183
#print axioms row7184
#print axioms row8285
#print axioms row8345
#print axioms row8403
#print axioms row8481
#print axioms row8547
#print axioms row8625
#print axioms row8701
#print axioms row8785
#print axioms row8845
#print axioms row9421
#print axioms row9473
#print axioms row9475
#print axioms row9547
#print axioms row9609
#print axioms row9671
#print axioms row9747
#print axioms row9827
#print axioms row9829
#print axioms row9931
#print axioms row9977
#print axioms row11059
#print axioms row11119
#print axioms row11177
#print axioms row11253
#print axioms row11319
#print axioms row11399
#print axioms row11475
#print axioms row11559
#print axioms row11619
#print axioms row12195
#print axioms row12196
#print axioms row12247
#print axioms row12248
#print axioms row12317
#print axioms row12318
#print axioms row12383
#print axioms row12384
#print axioms row12445
#print axioms row12446
#print axioms row12517
#print axioms row12518
#print axioms row12601
#print axioms row12602
#print axioms row12705
#print axioms row12706
#print axioms row12751
#print axioms row12752
#print axioms row13834
#print axioms row13894
#print axioms row13960
#print axioms row14028
#print axioms row14094
#print axioms row14160
#print axioms row14238
#print axioms row14332
#print axioms row14412
#print axioms matched
end Section6Pilot.Attach112470
