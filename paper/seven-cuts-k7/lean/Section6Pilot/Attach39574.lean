import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic39574
namespace Section6Pilot.Attach39574
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask39574 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[3, 76, 48], [3, 12, 112], [3, 12, 48, 64], [3, 76, 16, 32], [3, 12, 80, 32], [3, 12, 16, 96], [3, 12, 16, 32, 64], [3, 84, 40], [3, 20, 104], [3, 20, 40, 64], [3, 84, 8, 32], [3, 20, 72, 32], [3, 20, 8, 96], [3, 20, 8, 32, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [41, 66, 20], [41, 2, 84], [41, 2, 20, 64], [9, 66, 20, 32], [9, 2, 84, 32], [9, 2, 20, 96], [9, 2, 20, 32, 64], [41, 66, 4, 16], [41, 2, 68, 16], [41, 2, 4, 80], [41, 2, 4, 16, 64], [9, 66, 4, 48], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 66, 4, 16, 32], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [49, 66, 12], [49, 2, 76], [49, 2, 12, 64], [17, 66, 12, 32], [17, 2, 76, 32], [17, 2, 12, 96], [17, 2, 12, 32, 64], [33, 66, 12, 16], [33, 2, 76, 16], [33, 2, 12, 80], [33, 2, 12, 16, 64], [1, 66, 12, 48], [1, 2, 76, 48], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 66, 12, 16, 32], [1, 2, 76, 16, 32], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [49, 66, 4, 8], [49, 2, 68, 8], [49, 2, 4, 72], [49, 2, 4, 8, 64], [17, 66, 4, 40], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 66, 4, 8, 32], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [33, 66, 20, 8], [33, 2, 84, 8], [33, 2, 20, 72], [33, 2, 20, 8, 64], [1, 66, 20, 40], [1, 2, 84, 40], [1, 2, 20, 104], [1, 2, 20, 40, 64], [1, 66, 20, 8, 32], [1, 2, 84, 8, 32], [1, 2, 20, 72, 32], [1, 2, 20, 8, 96], [1, 2, 20, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 226 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,98,29⟩,⟨true,98,29⟩,⟨false,98,25⟩,⟨true,98,25⟩,⟨false,98,21⟩,⟨true,98,21⟩,⟨false,98,17⟩,⟨true,98,17⟩,⟨false,98,13⟩,⟨true,98,13⟩,⟨false,98,9⟩,⟨true,98,9⟩,⟨false,98,5⟩,⟨true,98,5⟩,⟨false,98,1⟩,⟨true,98,1⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,82,45⟩,⟨true,82,45⟩,⟨false,82,41⟩,⟨true,82,41⟩,⟨false,82,37⟩,⟨true,82,37⟩,⟨false,82,33⟩,⟨true,82,33⟩,⟨false,82,13⟩,⟨true,82,13⟩,⟨false,82,9⟩,⟨true,82,9⟩,⟨false,82,5⟩,⟨true,82,5⟩,⟨false,82,1⟩,⟨true,82,1⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,74,53⟩,⟨true,74,53⟩,⟨false,74,49⟩,⟨true,74,49⟩,⟨false,74,37⟩,⟨true,74,37⟩,⟨false,74,33⟩,⟨true,74,33⟩,⟨false,74,21⟩,⟨true,74,21⟩,⟨false,74,17⟩,⟨true,74,17⟩,⟨false,74,5⟩,⟨true,74,5⟩,⟨false,74,1⟩,⟨true,74,1⟩,⟨false,70,57⟩,⟨true,70,57⟩,⟨false,70,49⟩,⟨true,70,49⟩,⟨false,70,41⟩,⟨true,70,41⟩,⟨false,70,33⟩,⟨true,70,33⟩,⟨false,70,25⟩,⟨true,70,25⟩,⟨false,70,17⟩,⟨true,70,17⟩,⟨false,70,9⟩,⟨true,70,9⟩,⟨false,70,1⟩,⟨true,70,1⟩,⟨false,67,60⟩,⟨true,67,60⟩,⟨false,67,52⟩,⟨true,67,52⟩,⟨false,67,44⟩,⟨true,67,44⟩,⟨false,67,36⟩,⟨true,67,36⟩,⟨false,67,28⟩,⟨true,67,28⟩,⟨false,67,20⟩,⟨true,67,20⟩,⟨false,67,12⟩,⟨true,67,12⟩,⟨false,67,4⟩,⟨true,67,4⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,38,89⟩,⟨true,38,89⟩,⟨false,38,81⟩,⟨true,38,81⟩,⟨false,38,73⟩,⟨true,38,73⟩,⟨false,38,65⟩,⟨true,38,65⟩,⟨false,38,25⟩,⟨true,38,25⟩,⟨false,38,17⟩,⟨true,38,17⟩,⟨false,38,9⟩,⟨true,38,9⟩,⟨false,38,1⟩,⟨true,38,1⟩,⟨false,35,92⟩,⟨true,35,92⟩,⟨false,35,84⟩,⟨true,35,84⟩,⟨false,35,76⟩,⟨true,35,76⟩,⟨false,35,68⟩,⟨true,35,68⟩,⟨false,35,28⟩,⟨true,35,28⟩,⟨false,35,20⟩,⟨true,35,20⟩,⟨false,35,12⟩,⟨true,35,12⟩,⟨false,35,4⟩,⟨true,35,4⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,26,101⟩,⟨true,26,101⟩,⟨false,26,97⟩,⟨true,26,97⟩,⟨false,26,69⟩,⟨true,26,69⟩,⟨false,26,65⟩,⟨true,26,65⟩,⟨false,26,37⟩,⟨true,26,37⟩,⟨false,26,33⟩,⟨true,26,33⟩,⟨false,26,5⟩,⟨true,26,5⟩,⟨false,26,1⟩,⟨true,26,1⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-227]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 113, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row543 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 112 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row547 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [142, 150] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 112 41 80 = [142, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row561 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 112 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row562 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row641 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 114 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row645 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [142, 150] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 114 41 80 = [142, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row663 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 229 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 114 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row664 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 230 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row757 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [142] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 113 123 116 41 84 = [142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row765 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 113 123 116 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row782 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 232 → positive (val t A B rest) [49, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 49 68 = [49, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row783 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 231 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 113 123 116 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row901 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [142] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 113 121 118 41 84 = [142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row909 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 113 121 118 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row928 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 234 → positive (val t A B rest) [49, 69] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 49 68 = [49, 69] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row929 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 233 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 113 121 118 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1029 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 120 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1035 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [162, 183] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 120 49 72 = [162, 183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1036 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 236 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 49 72 = [49, 70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1051 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 235 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 120 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1145 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 122 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1149 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [162, 183] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 122 49 72 = [162, 183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1150 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 238 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 49 72 = [49, 70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1165 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 237 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 122 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1241 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 115 124 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1247 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [183] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 115 124 49 72 = [183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1248 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 240 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1249 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 115 124 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1273 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 239 → positive (val t A B rest) [142, 195] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 115 124 33 84 = [142, 195] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1425 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 113 126 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1431 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [183] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 113 126 49 72 = [183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1432 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 242 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1433 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 113 126 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1451 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 241 → positive (val t A B rest) [142, 195] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 113 126 33 84 = [142, 195] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1539 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [227, 229, 231, 233, 235, 237, 239, 241] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39574 i j = true →
      (12 : Nat).testBit i.val ≠ (12 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (12 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 229) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 229) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 231) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 231) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 233) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 233) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 235) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 235) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 237) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 237) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 239) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 239) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 241) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 241) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row1540 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [228, 230, 232, 234, 236, 238, 240, 242] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 39574 i j = true →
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
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 230) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 230) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 232) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 232) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 234) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 234) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 236) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 236) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 238) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 238) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 240) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 240) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 242) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 242) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row1561 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 243 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 104 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1562 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 244 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 104 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1665 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 245 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 106 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1666 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 246 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1773 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 247 → positive (val t A B rest) [142, 149] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 113 123 108 41 68 = [142, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1774 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 248 → positive (val t A B rest) [29, 36] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 108 41 68 = [29, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1915 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 249 → positive (val t A B rest) [142, 149] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 113 121 110 41 68 = [142, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1916 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 250 → positive (val t A B rest) [29, 36] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 110 41 68 = [29, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2033 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 251 → positive (val t A B rest) [142, 150] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 111 120 41 80 = [142, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2034 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 252 → positive (val t A B rest) [29, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 41 80 = [29, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2147 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 253 → positive (val t A B rest) [142, 150] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 109 122 41 80 = [142, 150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2148 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 254 → positive (val t A B rest) [29, 37] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 41 80 = [29, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2243 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 255 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 107 124 41 80 = [150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2244 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 256 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 41 80 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2427 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 257 → positive (val t A B rest) [150] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 105 126 41 80 = [150] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2428 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 258 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 105 126 41 80 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2537 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [243, 245, 247, 249, 251, 253, 255, 257] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39574 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 243) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 243) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 245) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 245) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 247) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 247) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 249) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 249) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 251) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 251) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 253) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 253) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 255) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 255) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 257) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 257) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)
theorem row2538 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [244, 246, 248, 250, 252, 254, 256, 258] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 39574 i j = true →
      (20 : Nat).testBit i.val ≠ (20 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (20 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 244) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 244) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 246) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 246) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 248) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 248) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 250) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 250) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 252) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 252) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 254) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 254) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 256) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 256) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 258) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 258) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)
theorem row3477 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [142] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 84 41 84 = [142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3478 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 84 41 84 = [29] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3484 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 84 41 80 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3486 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 84 33 84 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3497 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 84 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3581 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [142] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 86 41 84 = [142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3582 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 86 41 84 = [29] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3588 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [37] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 86 41 80 = [37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3590 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [82] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 86 33 84 = [82] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3605 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 86 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3704 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 92 49 76 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3705 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 92 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3712 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 92 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3719 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [114, 173] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 92 48 76 = [114, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3729 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [142, 195] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 113 119 92 33 84 = [142, 195] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3840 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 94 49 76 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3841 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 94 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3848 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 94 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3851 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [114, 173] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 94 48 76 = [114, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3863 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [142, 195] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 113 117 94 33 84 = [142, 195] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3947 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 113 95 116 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3948 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 116 9 112 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3953 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [142, 145] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 113 95 116 9 84 = [142, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3972 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 116 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4083 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 113 93 118 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4084 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 118 9 112 = [41] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4085 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [142, 145] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 113 93 118 9 84 = [142, 145] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4100 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 118 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4199 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 87 124 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4200 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 17 104 = [74] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4210 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 17 76 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4235 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 87 124 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4236 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4363 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 85 126 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4364 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [74] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 17 104 = [74] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4366 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 17 76 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4379 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 85 126 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4380 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4453 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [275, 277, 279, 281, 283, 285, 287, 289] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39574 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 285) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 287) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 289) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)
theorem row4454 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [276, 278, 280, 282, 284, 286, 288, 290] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 39574 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 84) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 84).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 84 →
      (univ \ Joint.decode 84).min' (by decide) ∈ J →
      ∃ i ∈ ([43, 41, 35, 33, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 286) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 288) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 290) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)
theorem row5399 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 307 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 76 33 76 = [169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5400 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 308 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 33 76 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5503 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 309 → positive (val t A B rest) [169] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 78 33 76 = [169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5504 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 310 → positive (val t A B rest) [56] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 33 76 = [56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5641 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 311 → positive (val t A B rest) [162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 113 111 92 33 76 = [162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5642 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 312 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 33 76 = [49, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5777 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 313 → positive (val t A B rest) [162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 113 109 94 33 76 = [162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5778 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 314 → positive (val t A B rest) [49, 56] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 94 33 76 = [49, 56] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5871 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 315 → positive (val t A B rest) [162, 165] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 113 95 108 17 76 = [162, 165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5872 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 316 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 108 17 76 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6003 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 317 → positive (val t A B rest) [162, 165] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 113 93 110 17 76 = [162, 165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6004 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 318 → positive (val t A B rest) [49, 52] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 17 76 = [49, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6151 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 319 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 79 124 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6152 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 320 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6297 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 321 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 77 126 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6298 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 322 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row6371 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [307, 309, 311, 313, 315, 317, 319, 321] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39574 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 307) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 307) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 309) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 309) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 311) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 311) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 313) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 313) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 315) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 315) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 317) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 317) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 319) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 319) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 321) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 321) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)
theorem row6372 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [308, 310, 312, 314, 316, 318, 320, 322] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 39574 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 76) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 76).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 76 →
      (univ \ Joint.decode 76).min' (by decide) ∈ J →
      ∃ i ∈ ([51, 49, 35, 33, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 308) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 308) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 310) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 310) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 312) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 312) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 314) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 314) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 316) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 316) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 318) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 318) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 320) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 320) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 322) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 322) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)
theorem row9213 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 56 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9215 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 371 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 113 127 56 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9216 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 372 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 56 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9309 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [114, 162, 173] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 58 76 48 = [114, 162, 173] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9311 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [121, 142, 199] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 113 125 58 84 40 = [121, 142, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9312 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [8, 29, 86] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 84 40 = [8, 29, 86] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9397 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 113 123 60 49 12 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9398 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 49 12 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9555 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [161, 162, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 113 121 62 49 12 = [161, 162, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9556 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 49 12 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9655 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 63 120 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9657 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 63 120 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9671 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [162, 183] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 113 63 120 49 72 = [162, 183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9672 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 49 72 = [49, 70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9779 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 61 122 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9781 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 61 122 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9795 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [162, 183] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 113 61 122 49 72 = [162, 183] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9796 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 49 72 = [49, 70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9917 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9921 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 49 76 = [162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9923 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9927 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [182] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 49 68 = [182] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9930 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9931 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9963 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 113 59 124 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10081 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [154] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 9 112 = [154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10085 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [162] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 49 76 = [162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10087 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [165] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 17 76 = [165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10091 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [182] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 49 68 = [182] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10094 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [70] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 49 72 = [70] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10095 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [187] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 17 104 = [187] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10125 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [121, 199] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 113 57 126 40 84 = [121, 199] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10207 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [371, 373, 375, 377, 379, 381, 383, 385] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39574 i j = true →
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
  · refine positive_of_mem (i := 371) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 371) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)
theorem row10208 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [372, 374, 376, 378, 380, 382, 384, 386] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 39574 i j = true →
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
  · refine positive_of_mem (i := 372) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 372) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)
theorem row10214 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10312 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 390 → positive (val t A B rest) [1, 49, 60] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 76 48 = [1, 49, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10392 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 392 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 60 49 12 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10542 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 394 → positive (val t A B rest) [48, 49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 49 12 = [48, 49, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10638 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 396 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 41 84 = [29] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10772 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 398 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 41 84 = [29] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10914 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 400 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 49 76 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11062 (agree : Realizes G t 39574) (rest : Nat → Prop) :
    val t A B rest 402 → positive (val t A B rest) [49] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 49 76 = [49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11168 (agree : Realizes G t 39574) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [388, 390, 392, 394, 396, 398, 400, 402] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 39574 i j = true →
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
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 390) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 390) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 392) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 392) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 394) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 394) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 396) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 396) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 398) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 398) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 400) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 400) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 402) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 402) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)
#print axioms row543
#print axioms row547
#print axioms row561
#print axioms row562
#print axioms row641
#print axioms row645
#print axioms row663
#print axioms row664
#print axioms row757
#print axioms row765
#print axioms row782
#print axioms row783
#print axioms row901
#print axioms row909
#print axioms row928
#print axioms row929
#print axioms row1029
#print axioms row1035
#print axioms row1036
#print axioms row1051
#print axioms row1145
#print axioms row1149
#print axioms row1150
#print axioms row1165
#print axioms row1241
#print axioms row1247
#print axioms row1248
#print axioms row1249
#print axioms row1273
#print axioms row1425
#print axioms row1431
#print axioms row1432
#print axioms row1433
#print axioms row1451
#print axioms row1539
#print axioms row1540
#print axioms row1561
#print axioms row1562
#print axioms row1665
#print axioms row1666
#print axioms row1773
#print axioms row1774
#print axioms row1915
#print axioms row1916
#print axioms row2033
#print axioms row2034
#print axioms row2147
#print axioms row2148
#print axioms row2243
#print axioms row2244
#print axioms row2427
#print axioms row2428
#print axioms row2537
#print axioms row2538
#print axioms row3477
#print axioms row3478
#print axioms row3484
#print axioms row3486
#print axioms row3497
#print axioms row3581
#print axioms row3582
#print axioms row3588
#print axioms row3590
#print axioms row3605
#print axioms row3704
#print axioms row3705
#print axioms row3712
#print axioms row3719
#print axioms row3729
#print axioms row3840
#print axioms row3841
#print axioms row3848
#print axioms row3851
#print axioms row3863
#print axioms row3947
#print axioms row3948
#print axioms row3953
#print axioms row3972
#print axioms row4083
#print axioms row4084
#print axioms row4085
#print axioms row4100
#print axioms row4199
#print axioms row4200
#print axioms row4210
#print axioms row4235
#print axioms row4236
#print axioms row4363
#print axioms row4364
#print axioms row4366
#print axioms row4379
#print axioms row4380
#print axioms row4453
#print axioms row4454
#print axioms row5399
#print axioms row5400
#print axioms row5503
#print axioms row5504
#print axioms row5641
#print axioms row5642
#print axioms row5777
#print axioms row5778
#print axioms row5871
#print axioms row5872
#print axioms row6003
#print axioms row6004
#print axioms row6151
#print axioms row6152
#print axioms row6297
#print axioms row6298
#print axioms row6371
#print axioms row6372
#print axioms row9213
#print axioms row9215
#print axioms row9216
#print axioms row9309
#print axioms row9311
#print axioms row9312
#print axioms row9397
#print axioms row9398
#print axioms row9555
#print axioms row9556
#print axioms row9655
#print axioms row9657
#print axioms row9671
#print axioms row9672
#print axioms row9779
#print axioms row9781
#print axioms row9795
#print axioms row9796
#print axioms row9917
#print axioms row9921
#print axioms row9923
#print axioms row9927
#print axioms row9930
#print axioms row9931
#print axioms row9963
#print axioms row10081
#print axioms row10085
#print axioms row10087
#print axioms row10091
#print axioms row10094
#print axioms row10095
#print axioms row10125
#print axioms row10207
#print axioms row10208
#print axioms row10214
#print axioms row10312
#print axioms row10392
#print axioms row10542
#print axioms row10638
#print axioms row10772
#print axioms row10914
#print axioms row11062
#print axioms row11168
#print axioms matched
end Section6Pilot.Attach39574
