import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic112468
namespace Section6Pilot.Attach112468
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask112468 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[3, 76, 48], [3, 12, 112], [3, 12, 48, 64], [3, 76, 16, 32], [3, 12, 80, 32], [3, 12, 16, 96], [3, 12, 16, 32, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [13, 50, 64], [13, 18, 96], [13, 18, 32, 64], [13, 34, 80], [13, 34, 16, 64], [13, 2, 112], [13, 2, 48, 64], [13, 2, 80, 32], [13, 2, 16, 96], [13, 2, 16, 32, 64], [5, 50, 72], [5, 50, 8, 64], [5, 18, 72, 32], [5, 18, 8, 96], [5, 18, 8, 32, 64], [5, 34, 72, 16], [5, 34, 8, 80], [5, 34, 8, 16, 64], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [9, 50, 68], [9, 50, 4, 64], [9, 18, 68, 32], [9, 18, 4, 96], [9, 18, 4, 32, 64], [9, 34, 68, 16], [9, 34, 4, 80], [9, 34, 4, 16, 64], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [1, 50, 76], [1, 50, 12, 64], [1, 18, 76, 32], [1, 18, 12, 96], [1, 18, 12, 32, 64], [1, 34, 76, 16], [1, 34, 12, 80], [1, 34, 12, 16, 64], [1, 2, 76, 48], [1, 2, 12, 112], [1, 2, 12, 48, 64], [1, 2, 76, 16, 32], [1, 2, 12, 80, 32], [1, 2, 12, 16, 96], [1, 2, 12, 16, 32, 64], [1, 50, 68, 8], [1, 50, 4, 72], [1, 50, 4, 8, 64], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [1, 34, 68, 8, 16], [1, 34, 4, 72, 16], [1, 34, 4, 8, 80], [1, 34, 4, 8, 16, 64], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 180 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,100,27⟩,⟨true,100,27⟩,⟨false,100,25⟩,⟨true,100,25⟩,⟨false,100,19⟩,⟨true,100,19⟩,⟨false,100,17⟩,⟨true,100,17⟩,⟨false,100,11⟩,⟨true,100,11⟩,⟨false,100,9⟩,⟨true,100,9⟩,⟨false,100,3⟩,⟨true,100,3⟩,⟨false,100,1⟩,⟨true,100,1⟩,⟨false,98,29⟩,⟨true,98,29⟩,⟨false,98,25⟩,⟨true,98,25⟩,⟨false,98,21⟩,⟨true,98,21⟩,⟨false,98,17⟩,⟨true,98,17⟩,⟨false,98,13⟩,⟨true,98,13⟩,⟨false,98,9⟩,⟨true,98,9⟩,⟨false,98,5⟩,⟨true,98,5⟩,⟨false,98,1⟩,⟨true,98,1⟩,⟨false,97,30⟩,⟨true,97,30⟩,⟨false,97,26⟩,⟨true,97,26⟩,⟨false,97,22⟩,⟨true,97,22⟩,⟨false,97,18⟩,⟨true,97,18⟩,⟨false,97,14⟩,⟨true,97,14⟩,⟨false,97,10⟩,⟨true,97,10⟩,⟨false,97,6⟩,⟨true,97,6⟩,⟨false,97,2⟩,⟨true,97,2⟩,⟨false,88,39⟩,⟨true,88,39⟩,⟨false,88,37⟩,⟨true,88,37⟩,⟨false,88,35⟩,⟨true,88,35⟩,⟨false,88,33⟩,⟨true,88,33⟩,⟨false,88,7⟩,⟨true,88,7⟩,⟨false,88,5⟩,⟨true,88,5⟩,⟨false,88,3⟩,⟨true,88,3⟩,⟨false,88,1⟩,⟨true,88,1⟩,⟨false,84,43⟩,⟨true,84,43⟩,⟨false,84,41⟩,⟨true,84,41⟩,⟨false,84,35⟩,⟨true,84,35⟩,⟨false,84,33⟩,⟨true,84,33⟩,⟨false,84,11⟩,⟨true,84,11⟩,⟨false,84,9⟩,⟨true,84,9⟩,⟨false,84,3⟩,⟨true,84,3⟩,⟨false,84,1⟩,⟨true,84,1⟩,⟨false,82,45⟩,⟨true,82,45⟩,⟨false,82,41⟩,⟨true,82,41⟩,⟨false,82,37⟩,⟨true,82,37⟩,⟨false,82,33⟩,⟨true,82,33⟩,⟨false,82,13⟩,⟨true,82,13⟩,⟨false,82,9⟩,⟨true,82,9⟩,⟨false,82,5⟩,⟨true,82,5⟩,⟨false,82,1⟩,⟨true,82,1⟩,⟨false,81,46⟩,⟨true,81,46⟩,⟨false,81,42⟩,⟨true,81,42⟩,⟨false,81,38⟩,⟨true,81,38⟩,⟨false,81,34⟩,⟨true,81,34⟩,⟨false,81,14⟩,⟨true,81,14⟩,⟨false,81,10⟩,⟨true,81,10⟩,⟨false,81,6⟩,⟨true,81,6⟩,⟨false,81,2⟩,⟨true,81,2⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,74,53⟩,⟨true,74,53⟩,⟨false,74,49⟩,⟨true,74,49⟩,⟨false,74,37⟩,⟨true,74,37⟩,⟨false,74,33⟩,⟨true,74,33⟩,⟨false,74,21⟩,⟨true,74,21⟩,⟨false,74,17⟩,⟨true,74,17⟩,⟨false,74,5⟩,⟨true,74,5⟩,⟨false,74,1⟩,⟨true,74,1⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,70,57⟩,⟨true,70,57⟩,⟨false,70,49⟩,⟨true,70,49⟩,⟨false,70,41⟩,⟨true,70,41⟩,⟨false,70,33⟩,⟨true,70,33⟩,⟨false,70,25⟩,⟨true,70,25⟩,⟨false,70,17⟩,⟨true,70,17⟩,⟨false,70,9⟩,⟨true,70,9⟩,⟨false,70,1⟩,⟨true,70,1⟩,⟨false,69,58⟩,⟨true,69,58⟩,⟨false,69,50⟩,⟨true,69,50⟩,⟨false,69,42⟩,⟨true,69,42⟩,⟨false,69,34⟩,⟨true,69,34⟩,⟨false,69,26⟩,⟨true,69,26⟩,⟨false,69,18⟩,⟨true,69,18⟩,⟨false,69,10⟩,⟨true,69,10⟩,⟨false,69,2⟩,⟨true,69,2⟩,⟨false,67,60⟩,⟨true,67,60⟩,⟨false,67,52⟩,⟨true,67,52⟩,⟨false,67,44⟩,⟨true,67,44⟩,⟨false,67,36⟩,⟨true,67,36⟩,⟨false,67,28⟩,⟨true,67,28⟩,⟨false,67,20⟩,⟨true,67,20⟩,⟨false,67,12⟩,⟨true,67,12⟩,⟨false,67,4⟩,⟨true,67,4⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,38,89⟩,⟨true,38,89⟩,⟨false,38,81⟩,⟨true,38,81⟩,⟨false,38,73⟩,⟨true,38,73⟩,⟨false,38,65⟩,⟨true,38,65⟩,⟨false,38,25⟩,⟨true,38,25⟩,⟨false,38,17⟩,⟨true,38,17⟩,⟨false,38,9⟩,⟨true,38,9⟩,⟨false,38,1⟩,⟨true,38,1⟩,⟨false,37,90⟩,⟨true,37,90⟩,⟨false,37,82⟩,⟨true,37,82⟩,⟨false,37,74⟩,⟨true,37,74⟩,⟨false,37,66⟩,⟨true,37,66⟩,⟨false,37,26⟩,⟨true,37,26⟩,⟨false,37,18⟩,⟨true,37,18⟩,⟨false,37,10⟩,⟨true,37,10⟩,⟨false,37,2⟩,⟨true,37,2⟩,⟨false,35,92⟩,⟨true,35,92⟩,⟨false,35,84⟩,⟨true,35,84⟩,⟨false,35,76⟩,⟨true,35,76⟩,⟨false,35,68⟩,⟨true,35,68⟩,⟨false,35,28⟩,⟨true,35,28⟩,⟨false,35,20⟩,⟨true,35,20⟩,⟨false,35,12⟩,⟨true,35,12⟩,⟨false,35,4⟩,⟨true,35,4⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,26,101⟩,⟨true,26,101⟩,⟨false,26,97⟩,⟨true,26,97⟩,⟨false,26,69⟩,⟨true,26,69⟩,⟨false,26,65⟩,⟨true,26,65⟩,⟨false,26,37⟩,⟨true,26,37⟩,⟨false,26,33⟩,⟨true,26,33⟩,⟨false,26,5⟩,⟨true,26,5⟩,⟨false,26,1⟩,⟨true,26,1⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,22,105⟩,⟨true,22,105⟩,⟨false,22,97⟩,⟨true,22,97⟩,⟨false,22,73⟩,⟨true,22,73⟩,⟨false,22,65⟩,⟨true,22,65⟩,⟨false,22,41⟩,⟨true,22,41⟩,⟨false,22,33⟩,⟨true,22,33⟩,⟨false,22,9⟩,⟨true,22,9⟩,⟨false,22,1⟩,⟨true,22,1⟩,⟨false,21,106⟩,⟨true,21,106⟩,⟨false,21,98⟩,⟨true,21,98⟩,⟨false,21,74⟩,⟨true,21,74⟩,⟨false,21,66⟩,⟨true,21,66⟩,⟨false,21,42⟩,⟨true,21,42⟩,⟨false,21,34⟩,⟨true,21,34⟩,⟨false,21,10⟩,⟨true,21,10⟩,⟨false,21,2⟩,⟨true,21,2⟩,⟨false,19,108⟩,⟨true,19,108⟩,⟨false,19,100⟩,⟨true,19,100⟩,⟨false,19,76⟩,⟨true,19,76⟩,⟨false,19,68⟩,⟨true,19,68⟩,⟨false,19,44⟩,⟨true,19,44⟩,⟨false,19,36⟩,⟨true,19,36⟩,⟨false,19,12⟩,⟨true,19,12⟩,⟨false,19,4⟩,⟨true,19,4⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-181]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 90, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row424 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 112 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row426 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 112 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row427 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row429 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [51] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 9 112 = [51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row436 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 112 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row451 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row454 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 112 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row455 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row507 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row508 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 114 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row512 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 114 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row513 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row515 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [51] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 9 112 = [51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row516 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 114 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row519 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 12 50 = [58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row522 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 114 76 34 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row559 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 68 50 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row560 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 114 72 50 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row646 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 116 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row647 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row648 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 116 50 68 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row649 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 50 68 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row726 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 118 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row727 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row728 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 118 9 50 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row729 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row732 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 118 72 50 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row814 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 120 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row815 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row816 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 120 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row894 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 122 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row895 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row900 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 122 68 50 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row901 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 68 50 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row976 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 124 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row977 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row979 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [59] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 18 76 = [59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row980 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 124 34 76 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row981 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 34 76 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row997 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [1, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 48 76 = [1, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1001 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 50 68 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1002 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 124 50 72 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1074 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 113 126 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1075 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1076 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 113 126 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1077 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1126 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [181, 183, 185, 187, 189, 191, 193, 195] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112468 i j = true →
      (13 : Nat).testBit i.val ≠ (13 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (13 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 181) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 183) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 195) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row1127 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [182, 184, 186, 188, 190, 192, 194, 196] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 112468 i j = true →
      (13 : Nat).testBit i.val ≠ (13 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (13 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 182) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 184) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row1129 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [18, 22, 25] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 104 13 96 = [18, 22, 25] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1134 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 104 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1135 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 104 50 72 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1138 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [122, 152, 170] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 104 34 72 = [122, 152, 170] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1200 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 106 76 34 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1201 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1203 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1205 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [18, 22, 25] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 13 96 = [18, 22, 25] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1217 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [27, 32, 73, 80] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 106 72 34 = [27, 32, 73, 80] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1282 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 108 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1283 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 108 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1384 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 110 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1385 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 110 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1386 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 110 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1387 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 110 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1465 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1466 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 120 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1467 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1468 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 120 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1494 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 120 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1495 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 120 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1569 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1576 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 122 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1577 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1587 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 122 13 34 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1705 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [1, 4] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 3 76 = [1, 4] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1716 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 107 124 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1717 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1718 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 107 124 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1719 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 34 76 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1733 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [27, 32, 73, 80] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 124 34 72 = [27, 32, 73, 80] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1802 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 105 126 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1803 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 105 126 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1808 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 105 126 72 50 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1809 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 105 126 72 50 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1884 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [197, 199, 201, 203, 205, 207, 209, 211] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 112468 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 197) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 199) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)
theorem row1885 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [198, 200, 202, 204, 206, 208, 210, 212] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 112468 i j = true →
      (18 : Nat).testBit i.val ≠ (18 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (18 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 104) (i := 23) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 104) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 104) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 104) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 104) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 104) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 104) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 104) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)
theorem row1886 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [108, 112, 115] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 100 13 96 = [108, 112, 115] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1887 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [18, 22, 25] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 100 13 96 = [18, 22, 25] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1892 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 100 50 68 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1893 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 100 50 68 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1896 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [137, 152, 169] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 100 34 68 = [137, 152, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1958 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 102 76 34 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1959 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 102 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1960 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 102 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1963 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [18, 22, 25] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 102 13 96 = [18, 22, 25] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1972 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [132, 137, 162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 102 68 34 = [132, 137, 162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1973 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [42, 47, 72, 79] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 102 68 34 = [42, 47, 72, 79] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2040 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 108 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2041 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 108 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2059 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 108 50 68 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2142 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 110 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2143 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 110 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2144 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 110 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2145 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 110 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2222 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 116 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2223 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 116 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2224 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 116 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2225 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 116 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2226 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 116 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2252 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 116 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2253 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 116 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2329 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 13 48 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2334 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 118 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2335 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2377 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 118 68 50 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2474 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 124 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2475 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 124 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2476 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 124 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2477 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 124 34 76 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2488 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [132, 137, 162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 124 34 68 = [132, 137, 162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2489 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [42, 47, 72, 79] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 124 34 68 = [42, 47, 72, 79] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2560 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 101 126 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2561 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 101 126 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2562 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 101 126 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2563 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 101 126 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2566 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 101 126 68 50 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2567 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 101 126 68 50 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2642 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [213, 215, 217, 219, 221, 223, 225, 227] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 100) (i := 27) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 100) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 100) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 100) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 100) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 100) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 100) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 100) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)
theorem row2643 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [214, 216, 218, 220, 222, 224, 226, 228] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 100) (i := 27) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 100) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 100) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 100) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 100) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 100) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 100) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 100) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)
theorem row4128 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [110, 112, 114] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 39) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 88 13 80 = [110, 112, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4129 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [20, 22, 24] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 39) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 88 13 80 = [20, 22, 24] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4134 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 261 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 39) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 88 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4135 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 262 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 39) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 88 50 72 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4200 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 90 76 18 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4201 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 90 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4204 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 263 → positive (val t A B rest) [110, 112, 114] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 90 13 80 = [110, 112, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4205 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 264 → positive (val t A B rest) [20, 22, 24] := by
  intro hv
  have hr : Selector.realizes t B A 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 90 13 80 = [20, 22, 24] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4282 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 92 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4283 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 266 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 92 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4294 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [107, 148] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 92 50 12 = [107, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4302 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 265 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 92 50 72 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4384 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 94 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4385 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 94 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4386 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 267 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 94 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4387 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 268 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 94 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4465 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 88) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 120 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4468 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 88) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 120 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4478 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 88) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 120 13 80 = [110, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4494 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 269 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 88) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 120 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4495 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 270 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 88) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 120 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4576 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 88) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 122 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4577 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 272 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 88) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 122 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4586 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 88) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 122 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4588 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 88) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 122 13 80 = [110, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4620 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 271 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 88) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 122 72 50 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4716 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 88) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 91 124 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4717 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 88) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 124 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4718 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 273 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 88) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 91 124 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4719 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 274 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 88) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 124 18 76 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4802 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 88) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 89 126 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4803 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 88) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 89 126 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4808 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 275 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 88) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 89 126 72 50 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4809 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 276 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 88) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 89 126 72 50 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4884 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [261, 263, 265, 267, 269, 271, 273, 275] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 112468 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 261) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 261) (rev := false) (d := 88) (i := 39) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 263) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 263) (rev := false) (d := 88) (i := 37) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 265) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 265) (rev := false) (d := 88) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 267) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 267) (rev := false) (d := 88) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 269) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 269) (rev := false) (d := 88) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 271) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 271) (rev := false) (d := 88) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 273) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 273) (rev := false) (d := 88) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 275) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 275) (rev := false) (d := 88) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)
theorem row4885 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [262, 264, 266, 268, 270, 272, 274, 276] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 112468 i j = true →
      (34 : Nat).testBit i.val ≠ (34 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (34 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 262) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 262) (rev := true) (d := 88) (i := 39) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 264) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 264) (rev := true) (d := 88) (i := 37) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 266) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 266) (rev := true) (d := 88) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 268) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 268) (rev := true) (d := 88) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 270) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 270) (rev := true) (d := 88) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 272) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 272) (rev := true) (d := 88) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 274) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 274) (rev := true) (d := 88) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 276) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 276) (rev := true) (d := 88) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 88 1 from ⟨z,hi⟩)
theorem row4886 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [110, 112, 114] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 84 13 80 = [110, 112, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4887 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 278 → positive (val t A B rest) [20, 22, 24] := by
  intro hv
  have hr : Selector.realizes t B A 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 84 13 80 = [20, 22, 24] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4892 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 277 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 84 43 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 84 50 68 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4958 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 86 76 18 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4962 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 279 → positive (val t A B rest) [110, 112, 114] := by
  intro hv
  have hr : Selector.realizes t A B 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 86 13 80 = [110, 112, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4963 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 280 → positive (val t A B rest) [20, 22, 24] := by
  intro hv
  have hr : Selector.realizes t B A 84 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 86 13 80 = [20, 22, 24] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5040 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 92 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5041 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 282 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 92 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5058 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 281 → positive (val t A B rest) [132, 162] := by
  intro hv
  have hr : Selector.realizes t A B 84 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 92 50 68 = [132, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5142 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 94 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5143 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 94 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5144 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 94 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5145 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 284 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 94 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5164 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 283 → positive (val t A B rest) [110, 112, 114, 123, 126, 129] := by
  intro hv
  have hr : Selector.realizes t A B 84 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 94 5 80 = [110, 112, 114, 123, 126, 129] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5222 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 116 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5223 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 286 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 116 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5224 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 116 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5236 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 116 13 80 = [110, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5252 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 285 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 84 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 116 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5334 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 118 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5335 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 288 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 118 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5346 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [110, 114] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 118 13 80 = [110, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5376 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 287 → positive (val t A B rest) [132, 162] := by
  intro hv
  have hr : Selector.realizes t A B 84 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 118 68 50 = [132, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5474 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 87 124 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5475 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5476 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 289 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 87 124 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5477 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 290 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 84 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 124 18 76 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5560 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 85 126 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5561 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5563 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 292 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 85 126 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5566 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 291 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 84 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 85 126 68 50 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5642 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [277, 279, 281, 283, 285, 287, 289, 291] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 277) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 277) (rev := false) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 279) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 279) (rev := false) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 281) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 281) (rev := false) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 283) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 283) (rev := false) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 285) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 285) (rev := false) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 287) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 287) (rev := false) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 289) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 289) (rev := false) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 291) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 291) (rev := false) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 84 1 from ⟨z,hi⟩)
theorem row5643 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [278, 280, 282, 284, 286, 288, 290, 292] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 84, ∀ j ∉ Joint.decode 84, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 278) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 278) (rev := true) (d := 84) (i := 43) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 43 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 280) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 280) (rev := true) (d := 84) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 282) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 282) (rev := true) (d := 84) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 284) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 284) (rev := true) (d := 84) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 286) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 286) (rev := true) (d := 84) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 288) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 288) (rev := true) (d := 84) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 290) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 290) (rev := true) (d := 84) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 292) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 292) (rev := true) (d := 84) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 84 1 from ⟨z,hi⟩)
theorem row7128 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 76 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7129 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7130 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 76 18 76 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7132 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 76 34 76 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7133 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 326 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 76 34 76 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7158 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 325 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 76 51 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 76 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7210 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 78 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7211 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7212 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 327 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 78 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7213 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 328 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 76 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 78 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7268 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 92 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7269 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 330 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 92 34 76 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7282 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 329 → positive (val t A B rest) [117, 122, 163, 170] := by
  intro hv
  have hr : Selector.realizes t A B 76 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 92 34 72 = [117, 122, 163, 170] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7348 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 94 76 18 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7349 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 332 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 94 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7364 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 331 → positive (val t A B rest) [117, 119, 163, 166] := by
  intro hv
  have hr : Selector.realizes t A B 76 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 94 72 18 = [117, 119, 163, 166] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7436 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 108 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7437 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 334 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 108 18 76 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7450 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 333 → positive (val t A B rest) [117, 119, 163, 166] := by
  intro hv
  have hr : Selector.realizes t A B 76 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 108 18 72 = [117, 119, 163, 166] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7516 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 110 76 34 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7517 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 336 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 110 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7532 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 335 → positive (val t A B rest) [117, 122, 163, 170] := by
  intro hv
  have hr : Selector.realizes t A B 76 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 110 72 34 = [117, 122, 163, 170] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7598 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 124 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7599 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7600 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 124 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7617 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7630 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 124 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7634 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 337 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 124 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7635 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 338 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 76 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 124 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7706 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 77 126 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7707 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7709 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 340 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 77 126 12 50 = [58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row7710 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 77 126 76 18 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7712 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 77 126 76 34 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7744 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 339 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 76 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 77 126 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7830 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [325, 327, 329, 331, 333, 335, 337, 339] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 325) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 325) (rev := false) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 327) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 327) (rev := false) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 329) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 329) (rev := false) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 331) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 331) (rev := false) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 333) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 333) (rev := false) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 335) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 335) (rev := false) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 337) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 337) (rev := false) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 339) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 339) (rev := false) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 76 1 from ⟨z,hi⟩)
theorem row7831 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [326, 328, 330, 332, 334, 336, 338, 340] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 76, ∀ j ∉ Joint.decode 76, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 326) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 326) (rev := true) (d := 76) (i := 51) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 51 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 328) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 328) (rev := true) (d := 76) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 330) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 330) (rev := true) (d := 76) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 332) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 332) (rev := true) (d := 76) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 334) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 334) (rev := true) (d := 76) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 336) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 336) (rev := true) (d := 76) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 338) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 338) (rev := true) (d := 76) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 340) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 340) (rev := true) (d := 76) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 76 1 from ⟨z,hi⟩)
theorem row7832 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 341 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 53) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 74 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7910 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 343 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 78 50 72 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7988 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 345 → positive (val t A B rest) [117, 119, 163, 166] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 90 72 18 = [117, 119, 163, 166] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8074 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 347 → positive (val t A B rest) [117, 122, 163, 170] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 107 94 34 72 = [117, 122, 163, 170] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8170 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 349 → positive (val t A B rest) [117, 122, 163, 170] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 74) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 106 72 34 = [117, 122, 163, 170] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8256 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 351 → positive (val t A B rest) [117, 119, 163, 166] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 74) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 91 110 18 72 = [117, 119, 163, 166] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8392 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 353 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 122 72 50 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8498 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 355 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 74) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 75 126 72 50 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row8560 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [341, 343, 345, 347, 349, 351, 353, 355] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 112468 i j = true →
      (48 : Nat).testBit i.val ≠ (48 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (48 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 341) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 341) (rev := false) (d := 74) (i := 53) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 343) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 343) (rev := false) (d := 74) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 345) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 345) (rev := false) (d := 74) (i := 37) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 347) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 347) (rev := false) (d := 74) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 349) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 349) (rev := false) (d := 74) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 351) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 351) (rev := false) (d := 74) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 353) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 353) (rev := false) (d := 74) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 355) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 355) (rev := false) (d := 74) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)
theorem row9316 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 70) (i := 57) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 70 50 68 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9374 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 70) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 78 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9470 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [132, 134, 162, 165] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 70) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 86 68 18 = [132, 134, 162, 165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9556 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [132, 137, 162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 70) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 94 34 68 = [132, 137, 162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9652 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [132, 137, 162, 169] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 70) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 102 68 34 = [132, 137, 162, 169] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9738 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [132, 134, 162, 165] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 87 110 18 68 = [132, 134, 162, 165] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9826 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 118 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9982 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 71 126 68 50 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10044 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [373, 375, 377, 379, 381, 383, 385, 387] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 70) (i := 57) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 70) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 70) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 70) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 70) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 70) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 70) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 70) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)
theorem row11554 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [107, 112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 56 13 48 = [107, 112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11555 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 56 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11556 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 56 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11557 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 422 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 56 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11558 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 421 → positive (val t A B rest) [94, 149, 152, 158] := by
  intro hv
  have hr : Selector.realizes t A B 56 71 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 56 76 32 = [94, 149, 152, 158] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11625 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11626 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 58 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11627 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11629 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 424 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 58 12 50 = [58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11630 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 58 76 18 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11632 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 58 76 34 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11652 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 423 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 58 72 50 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11714 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 60 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11715 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [17, 57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 50 12 = [17, 57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11716 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 60 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11717 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 426 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 60 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11740 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 425 → positive (val t A B rest) [107, 112, 113, 132, 133, 140, 141, 142] := by
  intro hv
  have hr : Selector.realizes t A B 56 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 60 9 48 = [107, 112, 113, 132, 133, 140, 141, 142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11800 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 62 9 50 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11801 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11802 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 62 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11803 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11804 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 427 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 121 62 72 50 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11805 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 428 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 56 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 62 72 50 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11870 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11871 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11872 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11874 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11882 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11883 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11896 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11897 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 430 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 120 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11904 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 429 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 120 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11966 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11967 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11968 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11969 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11970 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 13 48 = [113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11971 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 13 48 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11972 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11973 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11978 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row11979 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 13 34 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row11992 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 9 50 = [132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12000 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 12 50 = [147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12002 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 431 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 122 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12003 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 432 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 56 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 122 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12058 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 124 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12059 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12060 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 124 18 76 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12061 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [59] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 18 76 = [59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12062 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 124 34 76 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12079 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [17, 58] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 50 12 = [17, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12081 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 434 → positive (val t A B rest) [1, 65] := by
  intro hv
  have hr : Selector.realizes t B A 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 124 48 76 = [1, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12086 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 433 → positive (val t A B rest) [117, 163] := by
  intro hv
  have hr : Selector.realizes t A B 56 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 124 50 72 = [117, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12162 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 57 126 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12163 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 9 112 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12164 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 57 126 9 50 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12165 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12168 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 435 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 57 126 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12169 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 436 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 56 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 57 126 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12236 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [421, 423, 425, 427, 429, 431, 433, 435] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 421) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 421) (rev := false) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 423) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 423) (rev := false) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 425) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 425) (rev := false) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 427) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 427) (rev := false) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 429) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 429) (rev := false) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 431) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 431) (rev := false) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 433) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 433) (rev := false) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 435) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 435) (rev := false) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 56 1 from ⟨z,hi⟩)
theorem row12237 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [422, 424, 426, 428, 430, 432, 434, 436] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 56, ∀ j ∉ Joint.decode 56, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 422) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 422) (rev := true) (d := 56) (i := 71) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 71 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 424) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 424) (rev := true) (d := 56) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 426) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 426) (rev := true) (d := 56) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 428) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 428) (rev := true) (d := 56) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 430) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 430) (rev := true) (d := 56) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 432) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 432) (rev := true) (d := 56) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 434) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 434) (rev := true) (d := 56) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 436) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 436) (rev := true) (d := 56) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 56 1 from ⟨z,hi⟩)
theorem row12238 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [107, 112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 52 13 48 = [107, 112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12239 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12240 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 437 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 52 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12241 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12245 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [27, 28, 35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 5 48 = [27, 28, 35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12247 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 438 → positive (val t A B rest) [42, 43, 50, 51, 52] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 9 48 = [42, 43, 50, 51, 52] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12308 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12309 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12310 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12311 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12312 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [148] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 12 50 = [148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12314 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 76 18 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12316 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 76 34 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12324 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 5 50 = [117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12327 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 440 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 9 50 = [42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12332 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 439 → positive (val t A B rest) [91, 155] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 54 76 48 = [91, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12398 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 60 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12399 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [17, 57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 60 50 12 = [17, 57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12400 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 441 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 60 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12401 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 442 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 60 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12484 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 62 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12485 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12486 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 62 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12487 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12488 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 443 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 117 62 68 50 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12489 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 444 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 68 50 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12554 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12555 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12556 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12557 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12566 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12567 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12580 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12581 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 446 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12588 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [132, 147, 162] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 50 68 = [132, 147, 162] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12596 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 445 → positive (val t A B rest) [117, 118, 125, 127] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 116 5 48 = [117, 118, 125, 127] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12650 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12651 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12652 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12653 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12654 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 13 48 = [113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12655 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 13 48 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12656 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12657 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12662 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12668 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 5 50 = [117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12684 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 12 50 = [147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12686 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 447 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 118 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12687 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 448 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12742 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 124 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12743 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12744 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 124 18 76 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12745 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [59] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 18 76 = [59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12746 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 124 34 76 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12747 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 34 76 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12760 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 124 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12761 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12763 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 450 → positive (val t A B rest) [17, 58] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 50 12 = [17, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12764 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 449 → positive (val t A B rest) [91, 155] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 124 48 76 = [91, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12846 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 53 126 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12847 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12848 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 53 126 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12849 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12852 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 451 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 53 126 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12853 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 452 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12920 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [437, 439, 441, 443, 445, 447, 449, 451] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 437) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 437) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 439) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 439) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 441) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 441) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 443) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 443) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 445) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 445) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 447) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 447) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 449) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 449) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 451) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 451) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)
theorem row12921 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [438, 440, 442, 444, 446, 448, 450, 452] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 438) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 438) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 440) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 440) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 442) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 442) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 444) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 444) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 446) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 446) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 448) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 448) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 450) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 450) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 452) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 452) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)
theorem row12923 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 50 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row12924 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 50 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12930 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 453 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 50 76 34 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row12941 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 454 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 50 9 50 = [42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13018 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 455 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 54 9 50 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13019 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 456 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 54 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13076 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 457 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 58 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13077 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 458 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 58 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13134 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 62 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13135 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [17, 57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 50 12 = [17, 57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13136 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 459 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 62 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13137 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 460 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13211 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13242 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 114 9 50 = [132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13252 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 461 → positive (val t A B rest) [92, 156] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 114 12 112 = [92, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13253 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 462 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13328 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 463 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 118 9 50 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13329 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 464 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13421 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13422 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 465 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 122 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13423 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 466 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13508 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 51 126 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13509 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13512 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 467 → positive (val t A B rest) [152] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 51 126 34 76 = [152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13513 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 34 76 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13553 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 468 → positive (val t A B rest) [20, 21, 63, 64] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 34 12 = [20, 21, 63, 64] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13592 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [453, 455, 457, 459, 461, 463, 465, 467] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 453) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 453) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 455) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 455) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 457) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 457) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 459) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 459) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 461) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 461) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 463) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 463) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 465) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 465) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 467) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 467) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)
theorem row13593 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [454, 456, 458, 460, 462, 464, 466, 468] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 112468 i j = true →
      (76 : Nat).testBit i.val ≠ (76 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (76 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 454) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 454) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 456) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 456) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 458) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 458) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 460) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 460) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 462) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 462) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 464) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 464) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 466) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 466) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 468) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 468) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)
theorem row13594 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [107, 112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 49 13 48 = [107, 112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13595 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 49 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13596 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 49 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13602 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [132, 133, 140, 141, 142] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 49 9 48 = [132, 133, 140, 141, 142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13664 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 53 112 5 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13666 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 53 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13667 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 53 50 5 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13744 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 57 112 9 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13746 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 57 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13747 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 57 50 9 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13824 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 50 13 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13825 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 61 50 13 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13826 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 112 13 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13830 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 112 5 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13836 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 34 13 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13842 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 50 5 = [117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13850 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 115 61 50 9 = [132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13916 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [112] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 113 13 112 = [112] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13928 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 113 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13943 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 113 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13992 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [112, 141] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 117 9 112 = [112, 141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13994 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 117 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13995 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 117 50 5 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14034 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [107, 113, 132, 133, 140, 142] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 117 9 48 = [107, 113, 132, 133, 140, 142] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14084 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 121 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14086 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 121 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14087 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 121 50 9 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14088 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [117, 147, 163] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 121 50 72 = [117, 147, 163] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14171 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 125 50 13 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14172 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 51 125 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14176 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 51 125 18 76 = [149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14198 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 51 125 50 5 = [117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14292 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [469, 471, 473, 475, 477, 479, 481, 483] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 112468 i j = true →
      (76 : Nat).testBit i.val ≠ (76 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (76 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 49) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 49) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 49) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)
theorem row14293 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [470, 472, 474, 476, 478, 480, 482, 484] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 112468 i j = true →
      (76 : Nat).testBit i.val ≠ (76 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (76 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 484) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)
theorem row14294 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 44 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14295 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [17, 57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 44 50 12 = [17, 57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14296 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 44 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14297 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 44 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14302 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [110, 111, 152, 153, 154] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 44 34 12 = [110, 111, 152, 153, 154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14303 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [20, 21, 62, 63, 64] := by
  intro hv
  have hr : Selector.realizes t B A 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 44) (i := 83) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 44 34 12 = [20, 21, 62, 63, 64] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14364 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 46 76 34 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14365 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 46 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14366 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 46 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14367 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 46 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14370 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 46 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14371 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 44) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 46 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14438 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [107, 112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 60 13 48 = [107, 112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14439 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 60 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14440 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 60 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14441 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 60 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14464 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [107, 110, 111, 147, 148, 152, 153, 154] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 60 34 12 = [107, 110, 111, 147, 148, 152, 153, 154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14465 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [17, 20, 21, 57, 58, 62, 63, 64] := by
  intro hv
  have hr : Selector.realizes t B A 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 44) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 60 34 12 = [17, 20, 21, 57, 58, 62, 63, 64] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14526 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 62 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14527 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 62 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14529 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 62 12 50 = [58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14536 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 109 62 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14537 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 44) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 109 62 13 34 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14616 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 44) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 108 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14617 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 44) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 108 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14621 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [62] := by
  intro hv
  have hr : Selector.realizes t B A 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 44) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 108 34 76 = [62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14628 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [107, 148] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 44) (i := 19) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 108 50 12 = [107, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14712 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 110 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14713 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 110 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14715 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [18, 22, 25] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 110 13 96 = [18, 22, 25] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14720 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 110 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14721 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 44) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 110 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14783 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 124 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14784 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 124 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14786 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 124 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14801 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 124 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14814 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 124 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14815 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 44) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 124 34 76 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14886 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 45 126 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14887 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 45 126 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14889 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 45 126 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14898 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 45 126 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14899 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 45 126 13 34 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14921 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 44) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 45 126 12 50 = [57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14976 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [485, 487, 489, 491, 493, 495, 497, 499] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 44) (i := 83) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 44) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 44) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 44) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 44) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 44) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 44) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 44) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)
theorem row14977 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [486, 488, 490, 492, 494, 496, 498, 500] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 112468 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 486) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 44) (i := 83) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 488) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 44) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 44) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 44) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 44) (i := 19) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 44) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 44) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 44) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 44 1 from ⟨z,hi⟩)
theorem row14979 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 42) (i := 85) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 42 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15045 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 42) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 46 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15127 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 42) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 58 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15219 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 42) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 62 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15305 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 42) (i := 21) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 106 50 72 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15375 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 42) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 110 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15465 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 42) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 122 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15603 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 42) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 43 126 9 50 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15683 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [502, 504, 506, 508, 510, 512, 514, 516] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 112468 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 42) (i := 85) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 42) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 506) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 42) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 508) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 42) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 42) (i := 21) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 42) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 42) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 42) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 42 1 from ⟨z,hi⟩)
theorem row15685 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [22, 51] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 41) (i := 86) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 41 112 9 = [22, 51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15686 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 41) (i := 86) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 41 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15687 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 41) (i := 86) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 41 50 9 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15697 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 518 → positive (val t A B rest) [20, 21, 47, 48, 49] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 41) (i := 86) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 41 34 9 = [20, 21, 47, 48, 49] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15749 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 41) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 45 50 13 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15761 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 41) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 45 34 13 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15774 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 41) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 45 50 9 = [132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15775 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 520 → positive (val t A B rest) [42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 41) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 45 50 9 = [42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15841 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 41) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 57 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15842 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 41) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 57 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15843 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 522 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 41) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 57 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15925 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 524 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 41) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 0 107 61 34 13 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15932 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [109, 113, 114, 116] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 41) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 107 61 32 13 = [109, 113, 114, 116] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16006 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 41) (i := 22) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 105 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16007 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [17, 42, 43] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 41) (i := 22) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 105 50 9 = [17, 42, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16011 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 526 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 41) (i := 22) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 105 50 72 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16082 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 41) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 109 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16083 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 41) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 109 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16099 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 528 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 41) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 109 34 13 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16203 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 41) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 121 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16205 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 41) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 121 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16214 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 41) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 121 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16215 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 530 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 41) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 121 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16308 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 41) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 43 125 34 13 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16309 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 532 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 41) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 43 125 34 13 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16388 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [517, 519, 521, 523, 525, 527, 529, 531] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 112468 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 41) (i := 86) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 41) (i := 82) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 41) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 41) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 41) (i := 22) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 527) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 41) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 529) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 41) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 531) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 41) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)
theorem row16389 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [518, 520, 522, 524, 526, 528, 530, 532] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 112468 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 518) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 518) (rev := true) (d := 41) (i := 86) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 520) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 520) (rev := true) (d := 41) (i := 82) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 522) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 522) (rev := true) (d := 41) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 524) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 524) (rev := true) (d := 41) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 526) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 526) (rev := true) (d := 41) (i := 22) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 528) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 528) (rev := true) (d := 41) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 530) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 530) (rev := true) (d := 41) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 532) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 532) (rev := true) (d := 41) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)
theorem row16391 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 534 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 38) (i := 89) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 38 76 34 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16392 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 533 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 38) (i := 89) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 38 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16393 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 534 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 38) (i := 89) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 38 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16456 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 535 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 38) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 46 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16457 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 536 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 38) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 46 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16539 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 38) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 54 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16540 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 537 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 38) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 54 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16541 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 538 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 38) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 54 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16630 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 539 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 38) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 62 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16631 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 38) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 62 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16633 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 540 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 38) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 62 68 50 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16708 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 541 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 38) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 102 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16709 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 38) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 102 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16717 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 542 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 38) (i := 25) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 102 50 68 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16786 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 543 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 38) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 110 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row16787 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 544 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 38) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 110 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16877 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 38) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 118 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16879 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 546 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 38) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 118 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row16894 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 545 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 38) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 118 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17010 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 38) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 39 126 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17013 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [57, 62] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 38) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 39 126 34 76 = [57, 62] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17014 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 547 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 38) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 39 126 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17015 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 548 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 38) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 39 126 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17094 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [533, 535, 537, 539, 541, 543, 545, 547] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 533) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 533) (rev := false) (d := 38) (i := 89) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 535) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 535) (rev := false) (d := 38) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 537) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 537) (rev := false) (d := 38) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 539) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 539) (rev := false) (d := 38) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 541) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 541) (rev := false) (d := 38) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 543) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 543) (rev := false) (d := 38) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 545) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 545) (rev := false) (d := 38) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 547) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 547) (rev := false) (d := 38) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)
theorem row17095 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [534, 536, 538, 540, 542, 544, 546, 548] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 112468 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 534) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 534) (rev := true) (d := 38) (i := 89) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 536) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 536) (rev := true) (d := 38) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 538) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 538) (rev := true) (d := 38) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 540) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 540) (rev := true) (d := 38) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 542) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 542) (rev := true) (d := 38) (i := 25) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 544) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 544) (rev := true) (d := 38) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 546) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 546) (rev := true) (d := 38) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 548) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 548) (rev := true) (d := 38) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 38 1 from ⟨z,hi⟩)
theorem row17097 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 37) (i := 90) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 37 112 5 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17098 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 37) (i := 90) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 37 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17099 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 37) (i := 90) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 37 50 5 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17160 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 37) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 45 50 13 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17161 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 37) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 45 50 13 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17179 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 37) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 45 50 5 = [27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17253 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 37) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 53 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17254 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 37) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 53 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17255 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 37) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 53 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17336 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 37) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 103 61 34 13 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17337 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 37) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 0 103 61 34 13 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17416 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 37) (i := 26) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 101 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17417 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 37) (i := 26) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 101 50 5 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17437 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [20, 21, 32, 33, 34] := by
  intro hv
  have hr : Selector.realizes t B A 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 37) (i := 26) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 101 34 5 = [20, 21, 32, 33, 34] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17493 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 37) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 109 50 13 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17494 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 37) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 109 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17495 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 37) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 109 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17615 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 117 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17617 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 117 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17619 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [51] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 117 9 112 = [51] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17626 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 117 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17627 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [17, 23] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 117 13 48 = [17, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17641 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [2, 66] := by
  intro hv
  have hr : Selector.realizes t B A 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 117 12 112 = [2, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17717 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [22, 36] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 37) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 39 125 5 112 = [22, 36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17718 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 37) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 39 125 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17720 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 37) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 39 125 34 13 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17721 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 37) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 39 125 34 13 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17800 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [549, 551, 553, 555, 557, 559, 561, 563] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 112468 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 37) (i := 90) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 37) (i := 82) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 37) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 555) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 37) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 557) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 37) (i := 26) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 559) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 37) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 561) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 37) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 563) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 37) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 37 2 from ⟨z,hi⟩)
theorem row17801 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [550, 552, 554, 556, 558, 560, 562, 564] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 112468 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 37) (i := 90) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 37) (i := 82) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 37) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 556) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 37) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 558) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 37) (i := 26) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 560) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 37) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 562) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 37) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 564) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 37) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 37 2 from ⟨z,hi⟩)
theorem row18548 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 28) (i := 99) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 28 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18549 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [17, 57, 58] := by
  intro hv
  have hr : Selector.realizes t B A 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 28) (i := 99) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 28 50 12 = [17, 57, 58] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18550 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 581 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 28) (i := 99) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 28 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18551 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 582 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 28 99 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 28) (i := 99) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 28 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18618 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 30 76 18 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18619 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 30 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18620 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 30 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18621 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [17, 18, 19] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 30 13 18 = [17, 18, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18624 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 583 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 125 30 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18625 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 584 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 28 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 28) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 30 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18692 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [107, 112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 28) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 60 13 48 = [107, 112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18693 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 586 → positive (val t A B rest) [17, 22, 23] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 28) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 60 13 48 = [17, 22, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18694 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 585 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 28) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 60 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18695 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 586 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 28 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 28) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 60 76 48 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18780 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 28) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 62 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18781 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 588 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 28) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 93 62 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18792 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 587 → positive (val t A B rest) [112, 113] := by
  intro hv
  have hr : Selector.realizes t A B 28 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 28) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 93 62 13 48 = [112, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18870 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 589 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 28) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 92 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18871 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 590 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 28 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 28) (i := 35) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 92 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18966 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 591 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 94 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18967 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 592 → positive (val t A B rest) [17, 18, 19] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 94 13 18 = [17, 18, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18968 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 591 → positive (val t A B rest) [110, 112, 114] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 94 13 80 = [110, 112, 114] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18969 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 592 → positive (val t A B rest) [20, 22, 24] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 94 13 80 = [20, 22, 24] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18974 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 591 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 61 94 48 76 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18975 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 592 → positive (val t A B rest) [1, 57, 65] := by
  intro hv
  have hr : Selector.realizes t B A 28 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 28) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 94 48 76 = [1, 57, 65] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19037 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 594 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 594) (rev := true) (d := 28) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 124 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19038 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 593 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 124 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19054 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 593 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 124 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19068 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 593 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 28 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 124 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19140 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 595 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 29 126 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19143 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 596 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 28) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 29 126 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19144 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 595 → positive (val t A B rest) [113] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 29 126 13 48 = [113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19146 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 595 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 28 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 29 126 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row19230 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [581, 583, 585, 587, 589, 591, 593, 595] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 581) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 581) (rev := false) (d := 28) (i := 99) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 583) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 583) (rev := false) (d := 28) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 585) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 585) (rev := false) (d := 28) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 587) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 587) (rev := false) (d := 28) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 589) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 589) (rev := false) (d := 28) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 591) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 591) (rev := false) (d := 28) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 593) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 593) (rev := false) (d := 28) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 595) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 595) (rev := false) (d := 28) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 28 1 from ⟨z,hi⟩)
theorem row19231 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [582, 584, 586, 588, 590, 592, 594, 596] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 28, ∀ j ∉ Joint.decode 28, Census.bit 112468 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 28) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 28).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 28 →
      (univ \ Joint.decode 28).min' (by decide) ∈ J →
      ∃ i ∈ ([99, 97, 67, 65, 35, 33, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 582) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 582) (rev := true) (d := 28) (i := 99) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 99 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 584) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 584) (rev := true) (d := 28) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 586) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 586) (rev := true) (d := 28) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 588) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 588) (rev := true) (d := 28) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 590) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 590) (rev := true) (d := 28) (i := 35) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 592) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 592) (rev := true) (d := 28) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 594) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 594) (rev := true) (d := 28) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 596) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 596) (rev := true) (d := 28) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 28 1 from ⟨z,hi⟩)
theorem row19233 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 598 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 26 101 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 26) (i := 101) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 26 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19299 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 600 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 26 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 26) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 30 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19409 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [27, 73] := by
  intro hv
  have hr : Selector.realizes t B A 26 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 26) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 58 72 50 = [27, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19475 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 26 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 26) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 91 62 72 50 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19559 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [27, 57, 73] := by
  intro hv
  have hr : Selector.realizes t B A 26 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 26) (i := 37) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 90 50 72 = [27, 57, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19649 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [27, 73] := by
  intro hv
  have hr : Selector.realizes t B A 26 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 26) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 94 50 72 = [27, 73] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19719 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [17] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 122 13 50 = [17] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19721 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 122 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19725 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 26 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 122 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19855 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 26 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 26) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 27 126 18 76 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row19937 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [598, 600, 602, 604, 606, 608, 610, 612] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 26, ∀ j ∉ Joint.decode 26, Census.bit 112468 i j = true →
      (96 : Nat).testBit i.val ≠ (96 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 26) :=
    ⟨by decide,fun i => (96 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 26).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 26 →
      (univ \ Joint.decode 26).min' (by decide) ∈ J →
      ∃ i ∈ ([101, 97, 69, 65, 37, 33, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 598) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 26) (i := 101) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 101 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 600) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 26) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 602) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 26) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 604) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 26) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 606) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 26) (i := 37) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 608) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 26) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 610) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 26) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 612) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 26) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 26 1 from ⟨z,hi⟩)
theorem row19940 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 613 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 25 102 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 25) (i := 102) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 25 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20028 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 615 → positive (val t A B rest) [132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 25 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 25) (i := 98) (by decide) (by rfl)).mp hv
  have h : rows raw 90 123 29 50 9 = [132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20096 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 617 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 25 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 25) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 57 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20178 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 619 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 25 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 25) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 91 61 18 13 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20260 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 621 → positive (val t A B rest) [107, 132, 133] := by
  intro hv
  have hr : Selector.realizes t A B 25 38 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 25) (i := 38) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 89 50 9 = [107, 132, 133] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20336 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 623 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 25 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 25) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 90 59 93 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20468 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 625 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 25 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 25) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 121 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20562 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 627 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 25 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 25) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 27 125 18 13 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20642 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [613, 615, 617, 619, 621, 623, 625, 627] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 25, ∀ j ∉ Joint.decode 25, Census.bit 112468 i j = true →
      (68 : Nat).testBit i.val ≠ (68 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 25) :=
    ⟨by decide,fun i => (68 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 25).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 25 →
      (univ \ Joint.decode 25).min' (by decide) ∈ J →
      ∃ i ∈ ([102, 98, 70, 66, 38, 34, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 613) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 613) (rev := false) (d := 25) (i := 102) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 102 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 615) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 615) (rev := false) (d := 25) (i := 98) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 617) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 617) (rev := false) (d := 25) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 619) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 619) (rev := false) (d := 25) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 621) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 621) (rev := false) (d := 25) (i := 38) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 38 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 623) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 623) (rev := false) (d := 25) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 625) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 625) (rev := false) (d := 25) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 627) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 627) (rev := false) (d := 25) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 25 2 from ⟨z,hi⟩)
theorem row20645 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 22) (i := 105) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 22 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20646 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 22 105 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 22) (i := 105) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 22 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20708 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [107, 147, 148] := by
  intro hv
  have hr : Selector.realizes t A B 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 22) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 30 50 12 = [107, 147, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20711 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 22 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 22) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 30 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20802 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 22) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 54 13 18 = [108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20819 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 22 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 22) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 54 68 50 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20884 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 22) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 87 62 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20885 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 22) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 62 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20887 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 22 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 22) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 87 62 68 50 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row20962 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 22) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 86 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row20971 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [42, 57, 72] := by
  intro hv
  have hr : Selector.realizes t B A 22 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 22) (i := 41) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 86 50 68 = [42, 57, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21040 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 22) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 94 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21059 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [42, 72] := by
  intro hv
  have hr : Selector.realizes t B A 22 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 22) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 94 50 68 = [42, 72] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21130 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 118 13 50 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21136 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 118 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21137 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 118 5 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21149 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 22 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 118 13 34 = [20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21264 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [112, 126] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 23 126 5 112 = [112, 126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21267 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 126 18 76 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21268 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 23 126 5 50 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21269 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [17, 27, 28] := by
  intro hv
  have hr : Selector.realizes t B A 22 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 23 126 5 50 = [17, 27, 28] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row21348 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [629, 631, 633, 635, 637, 639, 641, 643] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 629) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 22) (i := 105) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 631) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 22) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 22) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 22) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 22) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 22) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 22) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 22) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 22 1 from ⟨z,hi⟩)
theorem row21349 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [630, 632, 634, 636, 638, 640, 642, 644] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 22, ∀ j ∉ Joint.decode 22, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 630) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 22) (i := 105) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 105 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 632) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 22) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 22) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 22) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 22) (i := 41) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 22) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 22) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 22) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 22 1 from ⟨z,hi⟩)
theorem row21352 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 645 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 21 106 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 21) (i := 106) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 21 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21414 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 647 → positive (val t A B rest) [107] := by
  intro hv
  have hr : Selector.realizes t A B 21 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 21) (i := 98) (by decide) (by rfl)).mp hv
  have h : rows raw 90 119 29 50 13 = [107] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21508 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 649 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 21 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 21) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 53 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21590 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 651 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 21 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 21) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 87 61 18 13 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21670 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 653 → positive (val t A B rest) [107, 117, 118] := by
  intro hv
  have hr : Selector.realizes t A B 21 42 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 21) (i := 42) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 85 50 5 = [107, 117, 118] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21748 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 655 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 21 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 21) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 90 55 93 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21880 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 657 → positive (val t A B rest) [107, 113] := by
  intro hv
  have hr : Selector.realizes t A B 21 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 21) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 117 13 48 = [107, 113] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row21972 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 659 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 21 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 21) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 23 125 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22054 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [645, 647, 649, 651, 653, 655, 657, 659] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 21, ∀ j ∉ Joint.decode 21, Census.bit 112468 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 21) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 21).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 21 →
      (univ \ Joint.decode 21).min' (by decide) ∈ J →
      ∃ i ∈ ([106, 98, 74, 66, 42, 34, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 645) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 645) (rev := false) (d := 21) (i := 106) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 106 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 647) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 647) (rev := false) (d := 21) (i := 98) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 649) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 649) (rev := false) (d := 21) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 651) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 651) (rev := false) (d := 21) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 653) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 653) (rev := false) (d := 21) (i := 42) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 42 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 655) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 655) (rev := false) (d := 21) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 657) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 657) (rev := false) (d := 21) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 659) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 659) (rev := false) (d := 21) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 21 2 from ⟨z,hi⟩)
theorem row22804 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 677 → positive (val t A B rest) [92, 112, 156] := by
  intro hv
  have hr : Selector.realizes t A B 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 14 112 12 = [92, 112, 156] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22805 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 678 → positive (val t A B rest) [2, 22, 66] := by
  intro hv
  have hr : Selector.realizes t B A 14 113 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 14 112 12 = [2, 22, 66] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22872 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 30 76 18 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22873 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 680 → positive (val t A B rest) [57, 59] := by
  intro hv
  have hr : Selector.realizes t B A 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 30 76 18 = [57, 59] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row22874 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 679 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 14 97 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 30 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22952 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 46 76 34 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22954 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 681 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 46 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row22955 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 682 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 14 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 46 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23034 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 62 76 50 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23035 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 684 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 62 76 50 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23044 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 683 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 14 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 62 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23124 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 78 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23125 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 686 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t B A 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 78 50 76 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23136 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 685 → positive (val t A B rest) [107, 148] := by
  intro hv
  have hr : Selector.realizes t A B 14 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 78 50 12 = [107, 148] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23200 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 687 → positive (val t A B rest) [147, 152] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 94 34 76 = [147, 152] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23202 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 687 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 94 13 18 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23242 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 687 → positive (val t A B rest) [107, 110, 111, 148, 153, 154] := by
  intro hv
  have hr : Selector.realizes t A B 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 94 34 12 = [107, 110, 111, 148, 153, 154] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23243 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 688 → positive (val t A B rest) [17, 20, 21, 58, 63, 64] := by
  intro hv
  have hr : Selector.realizes t B A 14 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 688) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 94 34 12 = [17, 20, 21, 58, 63, 64] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23292 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 689 → positive (val t A B rest) [147, 149] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 689) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 110 18 76 = [147, 149] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23294 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 689 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 689) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 110 13 34 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23295 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 690 → positive (val t A B rest) [17, 20, 21] := by
  intro hv
  have hr : Selector.realizes t B A 14 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 690) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 110 13 34 = [17, 20, 21] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23381 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 692 → positive (val t A B rest) [22] := by
  intro hv
  have hr : Selector.realizes t B A 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 692) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 126 13 112 = [22] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row23384 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 691 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 691) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 15 126 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23402 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 691 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 14 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 691) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 90 15 126 13 34 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23500 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [677, 679, 681, 683, 685, 687, 689, 691] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 677) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 677) (rev := false) (d := 14) (i := 113) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 679) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 679) (rev := false) (d := 14) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 681) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 681) (rev := false) (d := 14) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 683) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 683) (rev := false) (d := 14) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 685) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 685) (rev := false) (d := 14) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 687) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 687) (rev := false) (d := 14) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 689) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 689) (rev := false) (d := 14) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 691) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 691) (rev := false) (d := 14) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 14 1 from ⟨z,hi⟩)
theorem row23501 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [678, 680, 682, 684, 686, 688, 690, 692] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 14, ∀ j ∉ Joint.decode 14, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 678) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 678) (rev := true) (d := 14) (i := 113) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 113 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 680) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 680) (rev := true) (d := 14) (i := 97) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 97 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 682) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 682) (rev := true) (d := 14) (i := 81) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 684) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 684) (rev := true) (d := 14) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 686) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 686) (rev := true) (d := 14) (i := 49) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 688) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 688) (rev := true) (d := 14) (i := 33) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 690) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 690) (rev := true) (d := 14) (i := 17) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 692) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 692) (rev := true) (d := 14) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 14 1 from ⟨z,hi⟩)
theorem row23514 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 693 → positive (val t A B rest) [110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 13 114 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 693) (rev := false) (d := 13) (i := 114) (by decide) (by rfl)).mp hv
  have h : rows raw 90 127 13 34 13 = [110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23598 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 695 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 13 98 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 695) (rev := false) (d := 13) (i := 98) (by decide) (by rfl)).mp hv
  have h : rows raw 90 111 29 34 13 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23656 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 697 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 13 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 697) (rev := false) (d := 13) (i := 82) (by decide) (by rfl)).mp hv
  have h : rows raw 90 95 45 18 13 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23716 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 699 → positive (val t A B rest) [91, 147, 155] := by
  intro hv
  have hr : Selector.realizes t A B 13 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 699) (rev := false) (d := 13) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 90 79 61 76 48 = [91, 147, 155] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23792 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 701 → positive (val t A B rest) [147] := by
  intro hv
  have hr : Selector.realizes t A B 13 50 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 701) (rev := false) (d := 13) (i := 50) (by decide) (by rfl)).mp hv
  have h : rows raw 90 63 77 50 76 = [147] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row23908 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 703 → positive (val t A B rest) [107, 110, 111] := by
  intro hv
  have hr : Selector.realizes t A B 13 34 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 703) (rev := false) (d := 13) (i := 34) (by decide) (by rfl)).mp hv
  have h : rows raw 90 47 93 34 13 = [107, 110, 111] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24002 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 705 → positive (val t A B rest) [107, 108, 109] := by
  intro hv
  have hr : Selector.realizes t A B 13 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 705) (rev := false) (d := 13) (i := 18) (by decide) (by rfl)).mp hv
  have h : rows raw 90 31 109 18 13 = [107, 108, 109] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24090 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 707 → positive (val t A B rest) [126] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 707) (rev := false) (d := 13) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 15 125 5 112 = [126] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24092 (agree : Realizes G t 112468) (rest : Nat → Prop) :
    val t A B rest 707 → positive (val t A B rest) [141] := by
  intro hv
  have hr : Selector.realizes t A B 13 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 707) (rev := false) (d := 13) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 90 15 125 9 112 = [141] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row24172 (agree : Realizes G t 112468) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [693, 695, 697, 699, 701, 703, 705, 707] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 13, ∀ j ∉ Joint.decode 13, Census.bit 112468 i j = true →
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
  · refine positive_of_mem (i := 693) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 693) (rev := false) (d := 13) (i := 114) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 114 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 695) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 695) (rev := false) (d := 13) (i := 98) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 98 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 697) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 697) (rev := false) (d := 13) (i := 82) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 699) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 699) (rev := false) (d := 13) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 701) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 701) (rev := false) (d := 13) (i := 50) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 50 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 703) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 703) (rev := false) (d := 13) (i := 34) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 34 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 705) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 705) (rev := false) (d := 13) (i := 18) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 707) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 707) (rev := false) (d := 13) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 13 2 from ⟨z,hi⟩)
#print axioms row424
#print axioms row426
#print axioms row427
#print axioms row429
#print axioms row436
#print axioms row451
#print axioms row454
#print axioms row455
#print axioms row507
#print axioms row508
#print axioms row512
#print axioms row513
#print axioms row515
#print axioms row516
#print axioms row519
#print axioms row522
#print axioms row559
#print axioms row560
#print axioms row646
#print axioms row647
#print axioms row648
#print axioms row649
#print axioms row726
#print axioms row727
#print axioms row728
#print axioms row729
#print axioms row732
#print axioms row814
#print axioms row815
#print axioms row816
#print axioms row894
#print axioms row895
#print axioms row900
#print axioms row901
#print axioms row976
#print axioms row977
#print axioms row979
#print axioms row980
#print axioms row981
#print axioms row997
#print axioms row1001
#print axioms row1002
#print axioms row1074
#print axioms row1075
#print axioms row1076
#print axioms row1077
#print axioms row1126
#print axioms row1127
#print axioms row1129
#print axioms row1134
#print axioms row1135
#print axioms row1138
#print axioms row1200
#print axioms row1201
#print axioms row1203
#print axioms row1205
#print axioms row1217
#print axioms row1282
#print axioms row1283
#print axioms row1384
#print axioms row1385
#print axioms row1386
#print axioms row1387
#print axioms row1465
#print axioms row1466
#print axioms row1467
#print axioms row1468
#print axioms row1494
#print axioms row1495
#print axioms row1569
#print axioms row1576
#print axioms row1577
#print axioms row1587
#print axioms row1705
#print axioms row1716
#print axioms row1717
#print axioms row1718
#print axioms row1719
#print axioms row1733
#print axioms row1802
#print axioms row1803
#print axioms row1808
#print axioms row1809
#print axioms row1884
#print axioms row1885
#print axioms row1886
#print axioms row1887
#print axioms row1892
#print axioms row1893
#print axioms row1896
#print axioms row1958
#print axioms row1959
#print axioms row1960
#print axioms row1963
#print axioms row1972
#print axioms row1973
#print axioms row2040
#print axioms row2041
#print axioms row2059
#print axioms row2142
#print axioms row2143
#print axioms row2144
#print axioms row2145
#print axioms row2222
#print axioms row2223
#print axioms row2224
#print axioms row2225
#print axioms row2226
#print axioms row2252
#print axioms row2253
#print axioms row2329
#print axioms row2334
#print axioms row2335
#print axioms row2377
#print axioms row2474
#print axioms row2475
#print axioms row2476
#print axioms row2477
#print axioms row2488
#print axioms row2489
#print axioms row2560
#print axioms row2561
#print axioms row2562
#print axioms row2563
#print axioms row2566
#print axioms row2567
#print axioms row2642
#print axioms row2643
#print axioms row4128
#print axioms row4129
#print axioms row4134
#print axioms row4135
#print axioms row4200
#print axioms row4201
#print axioms row4204
#print axioms row4205
#print axioms row4282
#print axioms row4283
#print axioms row4294
#print axioms row4302
#print axioms row4384
#print axioms row4385
#print axioms row4386
#print axioms row4387
#print axioms row4465
#print axioms row4468
#print axioms row4478
#print axioms row4494
#print axioms row4495
#print axioms row4576
#print axioms row4577
#print axioms row4586
#print axioms row4588
#print axioms row4620
#print axioms row4716
#print axioms row4717
#print axioms row4718
#print axioms row4719
#print axioms row4802
#print axioms row4803
#print axioms row4808
#print axioms row4809
#print axioms row4884
#print axioms row4885
#print axioms row4886
#print axioms row4887
#print axioms row4892
#print axioms row4958
#print axioms row4962
#print axioms row4963
#print axioms row5040
#print axioms row5041
#print axioms row5058
#print axioms row5142
#print axioms row5143
#print axioms row5144
#print axioms row5145
#print axioms row5164
#print axioms row5222
#print axioms row5223
#print axioms row5224
#print axioms row5236
#print axioms row5252
#print axioms row5334
#print axioms row5335
#print axioms row5346
#print axioms row5376
#print axioms row5474
#print axioms row5475
#print axioms row5476
#print axioms row5477
#print axioms row5560
#print axioms row5561
#print axioms row5563
#print axioms row5566
#print axioms row5642
#print axioms row5643
#print axioms row7128
#print axioms row7129
#print axioms row7130
#print axioms row7132
#print axioms row7133
#print axioms row7158
#print axioms row7210
#print axioms row7211
#print axioms row7212
#print axioms row7213
#print axioms row7268
#print axioms row7269
#print axioms row7282
#print axioms row7348
#print axioms row7349
#print axioms row7364
#print axioms row7436
#print axioms row7437
#print axioms row7450
#print axioms row7516
#print axioms row7517
#print axioms row7532
#print axioms row7598
#print axioms row7599
#print axioms row7600
#print axioms row7617
#print axioms row7630
#print axioms row7634
#print axioms row7635
#print axioms row7706
#print axioms row7707
#print axioms row7709
#print axioms row7710
#print axioms row7712
#print axioms row7744
#print axioms row7830
#print axioms row7831
#print axioms row7832
#print axioms row7910
#print axioms row7988
#print axioms row8074
#print axioms row8170
#print axioms row8256
#print axioms row8392
#print axioms row8498
#print axioms row8560
#print axioms row9316
#print axioms row9374
#print axioms row9470
#print axioms row9556
#print axioms row9652
#print axioms row9738
#print axioms row9826
#print axioms row9982
#print axioms row10044
#print axioms row11554
#print axioms row11555
#print axioms row11556
#print axioms row11557
#print axioms row11558
#print axioms row11625
#print axioms row11626
#print axioms row11627
#print axioms row11629
#print axioms row11630
#print axioms row11632
#print axioms row11652
#print axioms row11714
#print axioms row11715
#print axioms row11716
#print axioms row11717
#print axioms row11740
#print axioms row11800
#print axioms row11801
#print axioms row11802
#print axioms row11803
#print axioms row11804
#print axioms row11805
#print axioms row11870
#print axioms row11871
#print axioms row11872
#print axioms row11874
#print axioms row11882
#print axioms row11883
#print axioms row11896
#print axioms row11897
#print axioms row11904
#print axioms row11966
#print axioms row11967
#print axioms row11968
#print axioms row11969
#print axioms row11970
#print axioms row11971
#print axioms row11972
#print axioms row11973
#print axioms row11978
#print axioms row11979
#print axioms row11992
#print axioms row12000
#print axioms row12002
#print axioms row12003
#print axioms row12058
#print axioms row12059
#print axioms row12060
#print axioms row12061
#print axioms row12062
#print axioms row12079
#print axioms row12081
#print axioms row12086
#print axioms row12162
#print axioms row12163
#print axioms row12164
#print axioms row12165
#print axioms row12168
#print axioms row12169
#print axioms row12236
#print axioms row12237
#print axioms row12238
#print axioms row12239
#print axioms row12240
#print axioms row12241
#print axioms row12245
#print axioms row12247
#print axioms row12308
#print axioms row12309
#print axioms row12310
#print axioms row12311
#print axioms row12312
#print axioms row12314
#print axioms row12316
#print axioms row12324
#print axioms row12327
#print axioms row12332
#print axioms row12398
#print axioms row12399
#print axioms row12400
#print axioms row12401
#print axioms row12484
#print axioms row12485
#print axioms row12486
#print axioms row12487
#print axioms row12488
#print axioms row12489
#print axioms row12554
#print axioms row12555
#print axioms row12556
#print axioms row12557
#print axioms row12566
#print axioms row12567
#print axioms row12580
#print axioms row12581
#print axioms row12588
#print axioms row12596
#print axioms row12650
#print axioms row12651
#print axioms row12652
#print axioms row12653
#print axioms row12654
#print axioms row12655
#print axioms row12656
#print axioms row12657
#print axioms row12662
#print axioms row12668
#print axioms row12684
#print axioms row12686
#print axioms row12687
#print axioms row12742
#print axioms row12743
#print axioms row12744
#print axioms row12745
#print axioms row12746
#print axioms row12747
#print axioms row12760
#print axioms row12761
#print axioms row12763
#print axioms row12764
#print axioms row12846
#print axioms row12847
#print axioms row12848
#print axioms row12849
#print axioms row12852
#print axioms row12853
#print axioms row12920
#print axioms row12921
#print axioms row12923
#print axioms row12924
#print axioms row12930
#print axioms row12941
#print axioms row13018
#print axioms row13019
#print axioms row13076
#print axioms row13077
#print axioms row13134
#print axioms row13135
#print axioms row13136
#print axioms row13137
#print axioms row13211
#print axioms row13242
#print axioms row13252
#print axioms row13253
#print axioms row13328
#print axioms row13329
#print axioms row13421
#print axioms row13422
#print axioms row13423
#print axioms row13508
#print axioms row13509
#print axioms row13512
#print axioms row13513
#print axioms row13553
#print axioms row13592
#print axioms row13593
#print axioms row13594
#print axioms row13595
#print axioms row13596
#print axioms row13602
#print axioms row13664
#print axioms row13666
#print axioms row13667
#print axioms row13744
#print axioms row13746
#print axioms row13747
#print axioms row13824
#print axioms row13825
#print axioms row13826
#print axioms row13830
#print axioms row13836
#print axioms row13842
#print axioms row13850
#print axioms row13916
#print axioms row13928
#print axioms row13943
#print axioms row13992
#print axioms row13994
#print axioms row13995
#print axioms row14034
#print axioms row14084
#print axioms row14086
#print axioms row14087
#print axioms row14088
#print axioms row14171
#print axioms row14172
#print axioms row14176
#print axioms row14198
#print axioms row14292
#print axioms row14293
#print axioms row14294
#print axioms row14295
#print axioms row14296
#print axioms row14297
#print axioms row14302
#print axioms row14303
#print axioms row14364
#print axioms row14365
#print axioms row14366
#print axioms row14367
#print axioms row14370
#print axioms row14371
#print axioms row14438
#print axioms row14439
#print axioms row14440
#print axioms row14441
#print axioms row14464
#print axioms row14465
#print axioms row14526
#print axioms row14527
#print axioms row14529
#print axioms row14536
#print axioms row14537
#print axioms row14616
#print axioms row14617
#print axioms row14621
#print axioms row14628
#print axioms row14712
#print axioms row14713
#print axioms row14715
#print axioms row14720
#print axioms row14721
#print axioms row14783
#print axioms row14784
#print axioms row14786
#print axioms row14801
#print axioms row14814
#print axioms row14815
#print axioms row14886
#print axioms row14887
#print axioms row14889
#print axioms row14898
#print axioms row14899
#print axioms row14921
#print axioms row14976
#print axioms row14977
#print axioms row14979
#print axioms row15045
#print axioms row15127
#print axioms row15219
#print axioms row15305
#print axioms row15375
#print axioms row15465
#print axioms row15603
#print axioms row15683
#print axioms row15685
#print axioms row15686
#print axioms row15687
#print axioms row15697
#print axioms row15749
#print axioms row15761
#print axioms row15774
#print axioms row15775
#print axioms row15841
#print axioms row15842
#print axioms row15843
#print axioms row15925
#print axioms row15932
#print axioms row16006
#print axioms row16007
#print axioms row16011
#print axioms row16082
#print axioms row16083
#print axioms row16099
#print axioms row16203
#print axioms row16205
#print axioms row16214
#print axioms row16215
#print axioms row16308
#print axioms row16309
#print axioms row16388
#print axioms row16389
#print axioms row16391
#print axioms row16392
#print axioms row16393
#print axioms row16456
#print axioms row16457
#print axioms row16539
#print axioms row16540
#print axioms row16541
#print axioms row16630
#print axioms row16631
#print axioms row16633
#print axioms row16708
#print axioms row16709
#print axioms row16717
#print axioms row16786
#print axioms row16787
#print axioms row16877
#print axioms row16879
#print axioms row16894
#print axioms row17010
#print axioms row17013
#print axioms row17014
#print axioms row17015
#print axioms row17094
#print axioms row17095
#print axioms row17097
#print axioms row17098
#print axioms row17099
#print axioms row17160
#print axioms row17161
#print axioms row17179
#print axioms row17253
#print axioms row17254
#print axioms row17255
#print axioms row17336
#print axioms row17337
#print axioms row17416
#print axioms row17417
#print axioms row17437
#print axioms row17493
#print axioms row17494
#print axioms row17495
#print axioms row17615
#print axioms row17617
#print axioms row17619
#print axioms row17626
#print axioms row17627
#print axioms row17641
#print axioms row17717
#print axioms row17718
#print axioms row17720
#print axioms row17721
#print axioms row17800
#print axioms row17801
#print axioms row18548
#print axioms row18549
#print axioms row18550
#print axioms row18551
#print axioms row18618
#print axioms row18619
#print axioms row18620
#print axioms row18621
#print axioms row18624
#print axioms row18625
#print axioms row18692
#print axioms row18693
#print axioms row18694
#print axioms row18695
#print axioms row18780
#print axioms row18781
#print axioms row18792
#print axioms row18870
#print axioms row18871
#print axioms row18966
#print axioms row18967
#print axioms row18968
#print axioms row18969
#print axioms row18974
#print axioms row18975
#print axioms row19037
#print axioms row19038
#print axioms row19054
#print axioms row19068
#print axioms row19140
#print axioms row19143
#print axioms row19144
#print axioms row19146
#print axioms row19230
#print axioms row19231
#print axioms row19233
#print axioms row19299
#print axioms row19409
#print axioms row19475
#print axioms row19559
#print axioms row19649
#print axioms row19719
#print axioms row19721
#print axioms row19725
#print axioms row19855
#print axioms row19937
#print axioms row19940
#print axioms row20028
#print axioms row20096
#print axioms row20178
#print axioms row20260
#print axioms row20336
#print axioms row20468
#print axioms row20562
#print axioms row20642
#print axioms row20645
#print axioms row20646
#print axioms row20708
#print axioms row20711
#print axioms row20802
#print axioms row20819
#print axioms row20884
#print axioms row20885
#print axioms row20887
#print axioms row20962
#print axioms row20971
#print axioms row21040
#print axioms row21059
#print axioms row21130
#print axioms row21136
#print axioms row21137
#print axioms row21149
#print axioms row21264
#print axioms row21267
#print axioms row21268
#print axioms row21269
#print axioms row21348
#print axioms row21349
#print axioms row21352
#print axioms row21414
#print axioms row21508
#print axioms row21590
#print axioms row21670
#print axioms row21748
#print axioms row21880
#print axioms row21972
#print axioms row22054
#print axioms row22804
#print axioms row22805
#print axioms row22872
#print axioms row22873
#print axioms row22874
#print axioms row22952
#print axioms row22954
#print axioms row22955
#print axioms row23034
#print axioms row23035
#print axioms row23044
#print axioms row23124
#print axioms row23125
#print axioms row23136
#print axioms row23200
#print axioms row23202
#print axioms row23242
#print axioms row23243
#print axioms row23292
#print axioms row23294
#print axioms row23295
#print axioms row23381
#print axioms row23384
#print axioms row23402
#print axioms row23500
#print axioms row23501
#print axioms row23514
#print axioms row23598
#print axioms row23656
#print axioms row23716
#print axioms row23792
#print axioms row23908
#print axioms row24002
#print axioms row24090
#print axioms row24092
#print axioms row24172
#print axioms matched
end Section6Pilot.Attach112468
