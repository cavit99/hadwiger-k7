import Section6Pilot.SlotCheck
import Section6Pilot.IndexBasic245752
namespace Section6Pilot.Attach245752
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask245752 SlotCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[7, 72, 48], [7, 8, 112], [7, 8, 48, 64], [7, 72, 16, 32], [7, 8, 80, 32], [7, 8, 16, 96], [7, 8, 16, 32, 64], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup (id : Nat) : Option Selector.Spec :=
  if id ≤ 68 then none else
    ([⟨false,112,15⟩,⟨true,112,15⟩,⟨false,112,13⟩,⟨true,112,13⟩,⟨false,112,11⟩,⟨true,112,11⟩,⟨false,112,9⟩,⟨true,112,9⟩,⟨false,112,7⟩,⟨true,112,7⟩,⟨false,112,5⟩,⟨true,112,5⟩,⟨false,112,3⟩,⟨true,112,3⟩,⟨false,112,1⟩,⟨true,112,1⟩,⟨false,104,23⟩,⟨true,104,23⟩,⟨false,104,21⟩,⟨true,104,21⟩,⟨false,104,19⟩,⟨true,104,19⟩,⟨false,104,17⟩,⟨true,104,17⟩,⟨false,104,7⟩,⟨true,104,7⟩,⟨false,104,5⟩,⟨true,104,5⟩,⟨false,104,3⟩,⟨true,104,3⟩,⟨false,104,1⟩,⟨true,104,1⟩,⟨false,88,39⟩,⟨true,88,39⟩,⟨false,88,37⟩,⟨true,88,37⟩,⟨false,88,35⟩,⟨true,88,35⟩,⟨false,88,33⟩,⟨true,88,33⟩,⟨false,88,7⟩,⟨true,88,7⟩,⟨false,88,5⟩,⟨true,88,5⟩,⟨false,88,3⟩,⟨true,88,3⟩,⟨false,88,1⟩,⟨true,88,1⟩,⟨false,76,51⟩,⟨true,76,51⟩,⟨false,76,49⟩,⟨true,76,49⟩,⟨false,76,35⟩,⟨true,76,35⟩,⟨false,76,33⟩,⟨true,76,33⟩,⟨false,76,19⟩,⟨true,76,19⟩,⟨false,76,17⟩,⟨true,76,17⟩,⟨false,76,3⟩,⟨true,76,3⟩,⟨false,76,1⟩,⟨true,76,1⟩,⟨false,74,53⟩,⟨true,74,53⟩,⟨false,74,49⟩,⟨true,74,49⟩,⟨false,74,37⟩,⟨true,74,37⟩,⟨false,74,33⟩,⟨true,74,33⟩,⟨false,74,21⟩,⟨true,74,21⟩,⟨false,74,17⟩,⟨true,74,17⟩,⟨false,74,5⟩,⟨true,74,5⟩,⟨false,74,1⟩,⟨true,74,1⟩,⟨false,73,54⟩,⟨true,73,54⟩,⟨false,73,50⟩,⟨true,73,50⟩,⟨false,73,38⟩,⟨true,73,38⟩,⟨false,73,34⟩,⟨true,73,34⟩,⟨false,73,22⟩,⟨true,73,22⟩,⟨false,73,18⟩,⟨true,73,18⟩,⟨false,73,6⟩,⟨true,73,6⟩,⟨false,73,2⟩,⟨true,73,2⟩,⟨false,56,71⟩,⟨true,56,71⟩,⟨false,56,69⟩,⟨true,56,69⟩,⟨false,56,67⟩,⟨true,56,67⟩,⟨false,56,65⟩,⟨true,56,65⟩,⟨false,56,7⟩,⟨true,56,7⟩,⟨false,56,5⟩,⟨true,56,5⟩,⟨false,56,3⟩,⟨true,56,3⟩,⟨false,56,1⟩,⟨true,56,1⟩,⟨false,52,75⟩,⟨true,52,75⟩,⟨false,52,73⟩,⟨true,52,73⟩,⟨false,52,67⟩,⟨true,52,67⟩,⟨false,52,65⟩,⟨true,52,65⟩,⟨false,52,11⟩,⟨true,52,11⟩,⟨false,52,9⟩,⟨true,52,9⟩,⟨false,52,3⟩,⟨true,52,3⟩,⟨false,52,1⟩,⟨true,52,1⟩,⟨false,50,77⟩,⟨true,50,77⟩,⟨false,50,73⟩,⟨true,50,73⟩,⟨false,50,69⟩,⟨true,50,69⟩,⟨false,50,65⟩,⟨true,50,65⟩,⟨false,50,13⟩,⟨true,50,13⟩,⟨false,50,9⟩,⟨true,50,9⟩,⟨false,50,5⟩,⟨true,50,5⟩,⟨false,50,1⟩,⟨true,50,1⟩,⟨false,49,78⟩,⟨true,49,78⟩,⟨false,49,74⟩,⟨true,49,74⟩,⟨false,49,70⟩,⟨true,49,70⟩,⟨false,49,66⟩,⟨true,49,66⟩,⟨false,49,14⟩,⟨true,49,14⟩,⟨false,49,10⟩,⟨true,49,10⟩,⟨false,49,6⟩,⟨true,49,6⟩,⟨false,49,2⟩,⟨true,49,2⟩,⟨false,44,83⟩,⟨true,44,83⟩,⟨false,44,81⟩,⟨true,44,81⟩,⟨false,44,67⟩,⟨true,44,67⟩,⟨false,44,65⟩,⟨true,44,65⟩,⟨false,44,19⟩,⟨true,44,19⟩,⟨false,44,17⟩,⟨true,44,17⟩,⟨false,44,3⟩,⟨true,44,3⟩,⟨false,44,1⟩,⟨true,44,1⟩,⟨false,42,85⟩,⟨true,42,85⟩,⟨false,42,81⟩,⟨true,42,81⟩,⟨false,42,69⟩,⟨true,42,69⟩,⟨false,42,65⟩,⟨true,42,65⟩,⟨false,42,21⟩,⟨true,42,21⟩,⟨false,42,17⟩,⟨true,42,17⟩,⟨false,42,5⟩,⟨true,42,5⟩,⟨false,42,1⟩,⟨true,42,1⟩,⟨false,41,86⟩,⟨true,41,86⟩,⟨false,41,82⟩,⟨true,41,82⟩,⟨false,41,70⟩,⟨true,41,70⟩,⟨false,41,66⟩,⟨true,41,66⟩,⟨false,41,22⟩,⟨true,41,22⟩,⟨false,41,18⟩,⟨true,41,18⟩,⟨false,41,6⟩,⟨true,41,6⟩,⟨false,41,2⟩,⟨true,41,2⟩,⟨false,28,99⟩,⟨true,28,99⟩,⟨false,28,97⟩,⟨true,28,97⟩,⟨false,28,67⟩,⟨true,28,67⟩,⟨false,28,65⟩,⟨true,28,65⟩,⟨false,28,35⟩,⟨true,28,35⟩,⟨false,28,33⟩,⟨true,28,33⟩,⟨false,28,3⟩,⟨true,28,3⟩,⟨false,28,1⟩,⟨true,28,1⟩,⟨false,26,101⟩,⟨true,26,101⟩,⟨false,26,97⟩,⟨true,26,97⟩,⟨false,26,69⟩,⟨true,26,69⟩,⟨false,26,65⟩,⟨true,26,65⟩,⟨false,26,37⟩,⟨true,26,37⟩,⟨false,26,33⟩,⟨true,26,33⟩,⟨false,26,5⟩,⟨true,26,5⟩,⟨false,26,1⟩,⟨true,26,1⟩,⟨false,25,102⟩,⟨true,25,102⟩,⟨false,25,98⟩,⟨true,25,98⟩,⟨false,25,70⟩,⟨true,25,70⟩,⟨false,25,66⟩,⟨true,25,66⟩,⟨false,25,38⟩,⟨true,25,38⟩,⟨false,25,34⟩,⟨true,25,34⟩,⟨false,25,6⟩,⟨true,25,6⟩,⟨false,25,2⟩,⟨true,25,2⟩,⟨false,14,113⟩,⟨true,14,113⟩,⟨false,14,97⟩,⟨true,14,97⟩,⟨false,14,81⟩,⟨true,14,81⟩,⟨false,14,65⟩,⟨true,14,65⟩,⟨false,14,49⟩,⟨true,14,49⟩,⟨false,14,33⟩,⟨true,14,33⟩,⟨false,14,17⟩,⟨true,14,17⟩,⟨false,14,1⟩,⟨true,14,1⟩,⟨false,13,114⟩,⟨true,13,114⟩,⟨false,13,98⟩,⟨true,13,98⟩,⟨false,13,82⟩,⟨true,13,82⟩,⟨false,13,66⟩,⟨true,13,66⟩,⟨false,13,50⟩,⟨true,13,50⟩,⟨false,13,34⟩,⟨true,13,34⟩,⟨false,13,18⟩,⟨true,13,18⟩,⟨false,13,2⟩,⟨true,13,2⟩,⟨false,11,116⟩,⟨true,11,116⟩,⟨false,11,100⟩,⟨true,11,100⟩,⟨false,11,84⟩,⟨true,11,84⟩,⟨false,11,68⟩,⟨true,11,68⟩,⟨false,11,52⟩,⟨true,11,52⟩,⟨false,11,36⟩,⟨true,11,36⟩,⟨false,11,20⟩,⟨true,11,20⟩,⟨false,11,4⟩,⟨true,11,4⟩,⟨false,7,120⟩,⟨true,7,120⟩,⟨false,7,104⟩,⟨true,7,104⟩,⟨false,7,88⟩,⟨true,7,88⟩,⟨false,7,72⟩,⟨true,7,72⟩,⟨false,7,56⟩,⟨true,7,56⟩,⟨false,7,40⟩,⟨true,7,40⟩,⟨false,7,24⟩,⟨true,7,24⟩,⟨false,7,8⟩,⟨true,7,8⟩] : List Selector.Spec)[id-69]?

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 34, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row160 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 7 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row161 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 7 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row162 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 7 80 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row164 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [40] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 7 96 = [40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row165 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 7 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row166 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 3 112 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row167 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 3 112 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row172 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 5 112 = [50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row173 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 5 112 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row175 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 5 80 = [19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row178 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 69 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 112 6 112 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row179 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 6 112 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row183 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 70 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 112 6 96 = [27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row200 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 34 125 114 5 112 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row201 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 5 112 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row202 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [39, 53] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 34 125 114 5 80 = [39, 53] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row203 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [5, 19] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 5 80 = [5, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row204 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 71 → positive (val t A B rest) [40, 54] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 34 125 114 5 96 = [40, 54] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row205 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 72 → positive (val t A B rest) [6, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 114 5 96 = [6, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row230 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 73 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 73) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 34 123 116 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row231 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 74 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 74) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row232 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 73 → positive (val t A B rest) [39, 46] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 73) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 34 123 116 3 80 = [39, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row233 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 74 → positive (val t A B rest) [5, 12] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 74) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 3 80 = [5, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row234 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 73 → positive (val t A B rest) [40, 47] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 73) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 34 123 116 3 96 = [40, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row235 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 74 → positive (val t A B rest) [6, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 74) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 116 3 96 = [6, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row260 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 75 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 75) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 34 121 118 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row261 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 76 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 76) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row262 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 75 → positive (val t A B rest) [39, 60] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 75) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 34 121 118 80 6 = [39, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row263 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 76 → positive (val t A B rest) [5, 26] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 76) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 80 6 = [5, 26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row264 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 75 → positive (val t A B rest) [40, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 75) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 34 121 118 96 6 = [40, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row265 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 76 → positive (val t A B rest) [6, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 76) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 121 118 96 6 = [6, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row298 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 7 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row299 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 7 112 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row300 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 7 80 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row302 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [40] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 7 96 = [40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row303 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 7 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row304 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 3 112 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row305 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 3 112 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row310 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 5 112 = [50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row311 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 5 112 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row313 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 5 80 = [19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row316 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 77 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 120 6 112 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row317 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 6 112 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row321 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 78 → positive (val t A B rest) [27] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 120 6 96 = [27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row354 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 79 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 79) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 34 117 122 5 112 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row355 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 80 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 80) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 5 112 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row356 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 79 → positive (val t A B rest) [39, 53] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 79) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 34 117 122 5 80 = [39, 53] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row357 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 80 → positive (val t A B rest) [5, 19] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 80) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 5 80 = [5, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row358 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 79 → positive (val t A B rest) [40, 54] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 79) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 34 117 122 5 96 = [40, 54] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row359 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 80 → positive (val t A B rest) [6, 20] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 80) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 122 5 96 = [6, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row392 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 34 115 124 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row393 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row394 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [39, 46] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 34 115 124 3 80 = [39, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row395 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [5, 12] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 3 80 = [5, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row396 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 81 → positive (val t A B rest) [40, 47] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 34 115 124 3 96 = [40, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row397 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 82 → positive (val t A B rest) [6, 13] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 124 3 96 = [6, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row430 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 34 113 126 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row431 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row432 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [39, 60] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 34 113 126 80 6 = [39, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row433 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [5, 26] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 80 6 = [5, 26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row434 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 83 → positive (val t A B rest) [40, 61] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 34 113 126 96 6 = [40, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row435 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 84 → positive (val t A B rest) [6, 27] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 113 126 96 6 = [6, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row460 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [69, 71, 73, 75, 77, 79, 81, 83] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245752 i j = true →
      (8 : Nat).testBit i.val ≠ (8 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (8 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 69) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 69) (rev := false) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 71) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 71) (rev := false) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 73) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 73) (rev := false) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 75) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 75) (rev := false) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 77) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 77) (rev := false) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 79) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 79) (rev := false) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 81) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 81) (rev := false) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 83) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 83) (rev := false) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)
theorem row461 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [70, 72, 74, 76, 78, 80, 82, 84] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 245752 i j = true →
      (8 : Nat).testBit i.val ≠ (8 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (8 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 70) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 70) (rev := true) (d := 112) (i := 15) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 72) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 72) (rev := true) (d := 112) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 74) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 74) (rev := true) (d := 112) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 76) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 76) (rev := true) (d := 112) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 78) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 78) (rev := true) (d := 112) (i := 7) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 80) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 80) (rev := true) (d := 112) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 82) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 82) (rev := true) (d := 112) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 84) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 84) (rev := true) (d := 112) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)
theorem row2296 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 181 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 52 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2297 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 182 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 75 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 52 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2326 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 183 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 34 125 54 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2327 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 184 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 125 54 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2372 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 185 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 60 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2373 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 186 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 52 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 60 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2400 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 187 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 34 117 62 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2401 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 188 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 52 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 117 62 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2436 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 34 63 116 7 80 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2452 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 189 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t A B 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 34 63 116 6 112 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2453 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 190 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 52 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 116 6 112 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2470 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 191 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 34 61 118 5 112 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2471 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 192 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 52 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 61 118 5 112 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2506 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 34 55 124 7 80 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2522 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 193 → positive (val t A B rest) [57] := by
  intro hv
  have hr : Selector.realizes t A B 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 34 55 124 6 112 = [57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2523 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 194 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 52 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 124 6 112 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2560 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 195 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 34 53 126 5 112 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2561 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 196 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 52 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 53 126 5 112 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2606 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [181, 183, 185, 187, 189, 191, 193, 195] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 245752 i j = true →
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
  · refine positive_of_mem (i := 181) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 181) (rev := false) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 183) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 183) (rev := false) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 185) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 185) (rev := false) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 187) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 187) (rev := false) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 189) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 189) (rev := false) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 191) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 191) (rev := false) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 193) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 193) (rev := false) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 195) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 195) (rev := false) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 52 1 from ⟨z,hi⟩)
theorem row2607 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [182, 184, 186, 188, 190, 192, 194, 196] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 52, ∀ j ∉ Joint.decode 52, Census.bit 245752 i j = true →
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
  · refine positive_of_mem (i := 182) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 182) (rev := true) (d := 52) (i := 75) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 75 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 184) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 184) (rev := true) (d := 52) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 186) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 186) (rev := true) (d := 52) (i := 67) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 188) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 188) (rev := true) (d := 52) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 190) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 190) (rev := true) (d := 52) (i := 11) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 192) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 192) (rev := true) (d := 52) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 194) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 194) (rev := true) (d := 52) (i := 3) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 196) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 196) (rev := true) (d := 52) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 52 1 from ⟨z,hi⟩)
theorem row2608 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 197 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 50 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2609 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 198 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 77 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 50 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2638 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 199 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 34 123 54 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2639 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 200 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 50 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 54 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2684 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 201 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 58 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2685 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 202 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 50 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 58 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2712 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 203 → positive (val t A B rest) [36, 57] := by
  intro hv
  have hr : Selector.realizes t A B 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 34 115 62 112 6 = [36, 57] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2713 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 204 → positive (val t A B rest) [2, 23] := by
  intro hv
  have hr : Selector.realizes t B A 50 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 62 112 6 = [2, 23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2752 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 205 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 34 63 114 3 112 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2753 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 206 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 50 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 114 3 112 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2782 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 207 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 34 59 118 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2783 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 208 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 50 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 118 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2822 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 209 → positive (val t A B rest) [43] := by
  intro hv
  have hr : Selector.realizes t A B 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 34 55 122 3 112 = [43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2823 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 210 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 50 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 122 3 112 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2872 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 211 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 34 51 126 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2873 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 212 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 50 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 126 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2918 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [197, 199, 201, 203, 205, 207, 209, 211] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 245752 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 197) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 197) (rev := false) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 199) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 199) (rev := false) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 201) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 201) (rev := false) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 203) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 203) (rev := false) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 205) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 205) (rev := false) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 207) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 207) (rev := false) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 209) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 209) (rev := false) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 211) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 211) (rev := false) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 50 1 from ⟨z,hi⟩)
theorem row2919 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [198, 200, 202, 204, 206, 208, 210, 212] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 50, ∀ j ∉ Joint.decode 50, Census.bit 245752 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 50) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 50).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 50 →
      (univ \ Joint.decode 50).min' (by decide) ∈ J →
      ∃ i ∈ ([77, 73, 69, 65, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 198) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 198) (rev := true) (d := 50) (i := 77) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 77 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 200) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 200) (rev := true) (d := 50) (i := 73) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 202) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 202) (rev := true) (d := 50) (i := 69) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 204) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 204) (rev := true) (d := 50) (i := 65) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 206) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 206) (rev := true) (d := 50) (i := 13) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 208) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 208) (rev := true) (d := 50) (i := 9) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 210) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 210) (rev := true) (d := 50) (i := 5) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 212) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 212) (rev := true) (d := 50) (i := 1) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 50 1 from ⟨z,hi⟩)
theorem row2920 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 213 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 49 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2921 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 214 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 49 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2950 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 215 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 34 123 53 112 5 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2951 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 216 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mp hv
  have h : rows raw 0 123 53 112 5 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2996 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 217 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 34 119 57 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2997 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 218 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mp hv
  have h : rows raw 0 119 57 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3024 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 219 → positive (val t A B rest) [36, 50] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 34 115 61 112 5 = [36, 50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3025 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 220 → positive (val t A B rest) [2, 16] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mp hv
  have h : rows raw 0 115 61 112 5 = [2, 16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3063 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 113 7 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3070 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 221 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 34 63 113 5 112 = [50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3071 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 222 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 113 5 112 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3094 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 223 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 34 59 117 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3095 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 224 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mp hv
  have h : rows raw 0 59 117 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3133 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 121 7 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3140 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 225 → positive (val t A B rest) [50] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 34 55 121 5 112 = [50] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3141 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 226 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mp hv
  have h : rows raw 0 55 121 5 112 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3184 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 227 → positive (val t A B rest) [36, 43] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 34 51 125 3 112 = [36, 43] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3185 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 228 → positive (val t A B rest) [2, 9] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mp hv
  have h : rows raw 0 51 125 3 112 = [2, 9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3230 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [213, 215, 217, 219, 221, 223, 225, 227] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 245752 i j = true →
      (72 : Nat).testBit i.val ≠ (72 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (72 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 213) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 213) (rev := false) (d := 49) (i := 78) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 215) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 215) (rev := false) (d := 49) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 217) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 217) (rev := false) (d := 49) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 219) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 219) (rev := false) (d := 49) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 221) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 221) (rev := false) (d := 49) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 223) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 223) (rev := false) (d := 49) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 225) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 225) (rev := false) (d := 49) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 227) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 227) (rev := false) (d := 49) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)
theorem row3231 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [214, 216, 218, 220, 222, 224, 226, 228] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 245752 i j = true →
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
  · refine positive_of_mem (i := 214) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 214) (rev := true) (d := 49) (i := 78) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 216) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 216) (rev := true) (d := 49) (i := 74) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 218) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 218) (rev := true) (d := 49) (i := 70) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 220) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 220) (rev := true) (d := 49) (i := 66) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 222) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 222) (rev := true) (d := 49) (i := 14) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 224) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 224) (rev := true) (d := 49) (i := 10) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 226) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 226) (rev := true) (d := 49) (i := 6) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 228) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 228) (rev := true) (d := 49) (i := 2) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)
theorem row5638 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 7 112 7 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5639 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [2] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 7 112 7 = [2] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5640 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [39] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 7 80 7 = [39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5645 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 7 112 3 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5646 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 7 80 3 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5651 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 7 112 5 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5657 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 374 → positive (val t A B rest) [23] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 0 127 7 112 6 = [23] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5662 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 373 → positive (val t A B rest) [35, 37] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mp hv
  have h : rows raw 34 127 7 48 7 = [35, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5690 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [36, 40] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 34 111 23 96 7 = [36, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5691 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 23 96 7 = [2, 6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5694 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [43, 47] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 34 111 23 96 3 = [43, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5695 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 23 96 3 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5698 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [50, 54] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 34 111 23 96 5 = [50, 54] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5699 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 23 96 5 = [16, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5702 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 375 → positive (val t A B rest) [57, 61] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 34 111 23 96 6 = [57, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5703 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 376 → positive (val t A B rest) [23, 27] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 7) (i := 104) (by decide) (by rfl)).mp hv
  have h : rows raw 0 111 23 96 6 = [23, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5722 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [36, 39] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 34 95 39 80 7 = [36, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5723 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 39 80 7 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5726 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [43, 46] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 34 95 39 80 3 = [43, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5727 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 39 80 3 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5730 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [50, 53] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 34 95 39 80 5 = [50, 53] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5731 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [16, 19] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 39 80 5 = [16, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5734 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 377 → positive (val t A B rest) [57, 60] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 34 95 39 80 6 = [57, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5735 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 378 → positive (val t A B rest) [23, 26] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 7) (i := 88) (by decide) (by rfl)).mp hv
  have h : rows raw 0 95 39 80 6 = [23, 26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5760 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 379 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mp hv
  have h : rows raw 34 79 55 7 48 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5761 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 380 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 7) (i := 72) (by decide) (by rfl)).mp hv
  have h : rows raw 0 79 55 7 48 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5796 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 381 → positive (val t A B rest) [35, 36, 37] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 7) (i := 56) (by decide) (by rfl)).mp hv
  have h : rows raw 34 63 71 48 7 = [35, 36, 37] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5797 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 382 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 7) (i := 56) (by decide) (by rfl)).mp hv
  have h : rows raw 0 63 71 48 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5822 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [36, 39] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 34 47 87 7 80 = [36, 39] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5823 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [2, 5] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 87 7 80 = [2, 5] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5824 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [43, 46] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 34 47 87 3 80 = [43, 46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5825 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [9, 12] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 87 3 80 = [9, 12] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5826 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [50, 53] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 34 47 87 5 80 = [50, 53] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5827 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [16, 19] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 87 5 80 = [16, 19] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5828 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 383 → positive (val t A B rest) [57, 60] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 34 47 87 6 80 = [57, 60] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5829 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 384 → positive (val t A B rest) [23, 26] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 7) (i := 40) (by decide) (by rfl)).mp hv
  have h : rows raw 0 47 87 6 80 = [23, 26] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5848 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [36, 40] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 34 31 103 7 96 = [36, 40] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5849 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [2, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 103 7 96 = [2, 6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5850 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [43, 47] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 34 31 103 3 96 = [43, 47] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5851 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [9, 13] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 103 3 96 = [9, 13] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5852 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [50, 54] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 34 31 103 5 96 = [50, 54] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5853 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [16, 20] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 103 5 96 = [16, 20] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5854 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 385 → positive (val t A B rest) [57, 61] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 34 31 103 6 96 = [57, 61] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5855 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 386 → positive (val t A B rest) [23, 27] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 7) (i := 24) (by decide) (by rfl)).mp hv
  have h : rows raw 0 31 103 6 96 = [23, 27] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5874 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 34 15 119 7 112 = [36] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5879 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [6] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 119 7 96 = [6] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5881 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 119 3 112 = [9] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5882 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 387 → positive (val t A B rest) [46] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 34 15 119 3 80 = [46] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5887 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [16] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 119 5 112 = [16] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5899 (agree : Realizes G t 245752) (rest : Nat → Prop) :
    val t A B rest 388 → positive (val t A B rest) [1, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 7) (i := 8) (by decide) (by rfl)).mp hv
  have h : rows raw 0 15 119 7 48 = [1, 3] := by decide +kernel
  rw [← h]
  refine force agree checked matched _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5910 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [373, 375, 377, 379, 381, 383, 385, 387] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 245752 i j = true →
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
  · refine positive_of_mem (i := 373) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 373) (rev := false) (d := 7) (i := 120) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 375) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 375) (rev := false) (d := 7) (i := 104) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 377) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 377) (rev := false) (d := 7) (i := 88) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 379) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 379) (rev := false) (d := 7) (i := 72) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 381) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 381) (rev := false) (d := 7) (i := 56) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 383) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 383) (rev := false) (d := 7) (i := 40) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 385) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 385) (rev := false) (d := 7) (i := 24) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 387) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 387) (rev := false) (d := 7) (i := 8) (by decide) (by rfl)).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)
theorem row5911 (agree : Realizes G t 245752) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [374, 376, 378, 380, 382, 384, 386, 388] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 245752 i j = true →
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
  · refine positive_of_mem (i := 374) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 374) (rev := true) (d := 7) (i := 120) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 376) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 376) (rev := true) (d := 7) (i := 104) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 378) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 378) (rev := true) (d := 7) (i := 88) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 380) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 380) (rev := true) (d := 7) (i := 72) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 382) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 382) (rev := true) (d := 7) (i := 56) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 384) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 384) (rev := true) (d := 7) (i := 40) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 386) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 386) (rev := true) (d := 7) (i := 24) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 388) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 388) (rev := true) (d := 7) (i := 8) (by decide) (by rfl)).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)
#print axioms row160
#print axioms row161
#print axioms row162
#print axioms row164
#print axioms row165
#print axioms row166
#print axioms row167
#print axioms row172
#print axioms row173
#print axioms row175
#print axioms row178
#print axioms row179
#print axioms row183
#print axioms row200
#print axioms row201
#print axioms row202
#print axioms row203
#print axioms row204
#print axioms row205
#print axioms row230
#print axioms row231
#print axioms row232
#print axioms row233
#print axioms row234
#print axioms row235
#print axioms row260
#print axioms row261
#print axioms row262
#print axioms row263
#print axioms row264
#print axioms row265
#print axioms row298
#print axioms row299
#print axioms row300
#print axioms row302
#print axioms row303
#print axioms row304
#print axioms row305
#print axioms row310
#print axioms row311
#print axioms row313
#print axioms row316
#print axioms row317
#print axioms row321
#print axioms row354
#print axioms row355
#print axioms row356
#print axioms row357
#print axioms row358
#print axioms row359
#print axioms row392
#print axioms row393
#print axioms row394
#print axioms row395
#print axioms row396
#print axioms row397
#print axioms row430
#print axioms row431
#print axioms row432
#print axioms row433
#print axioms row434
#print axioms row435
#print axioms row460
#print axioms row461
#print axioms row2296
#print axioms row2297
#print axioms row2326
#print axioms row2327
#print axioms row2372
#print axioms row2373
#print axioms row2400
#print axioms row2401
#print axioms row2436
#print axioms row2452
#print axioms row2453
#print axioms row2470
#print axioms row2471
#print axioms row2506
#print axioms row2522
#print axioms row2523
#print axioms row2560
#print axioms row2561
#print axioms row2606
#print axioms row2607
#print axioms row2608
#print axioms row2609
#print axioms row2638
#print axioms row2639
#print axioms row2684
#print axioms row2685
#print axioms row2712
#print axioms row2713
#print axioms row2752
#print axioms row2753
#print axioms row2782
#print axioms row2783
#print axioms row2822
#print axioms row2823
#print axioms row2872
#print axioms row2873
#print axioms row2918
#print axioms row2919
#print axioms row2920
#print axioms row2921
#print axioms row2950
#print axioms row2951
#print axioms row2996
#print axioms row2997
#print axioms row3024
#print axioms row3025
#print axioms row3063
#print axioms row3070
#print axioms row3071
#print axioms row3094
#print axioms row3095
#print axioms row3133
#print axioms row3140
#print axioms row3141
#print axioms row3184
#print axioms row3185
#print axioms row3230
#print axioms row3231
#print axioms row5638
#print axioms row5639
#print axioms row5640
#print axioms row5645
#print axioms row5646
#print axioms row5651
#print axioms row5657
#print axioms row5662
#print axioms row5690
#print axioms row5691
#print axioms row5694
#print axioms row5695
#print axioms row5698
#print axioms row5699
#print axioms row5702
#print axioms row5703
#print axioms row5722
#print axioms row5723
#print axioms row5726
#print axioms row5727
#print axioms row5730
#print axioms row5731
#print axioms row5734
#print axioms row5735
#print axioms row5760
#print axioms row5761
#print axioms row5796
#print axioms row5797
#print axioms row5822
#print axioms row5823
#print axioms row5824
#print axioms row5825
#print axioms row5826
#print axioms row5827
#print axioms row5828
#print axioms row5829
#print axioms row5848
#print axioms row5849
#print axioms row5850
#print axioms row5851
#print axioms row5852
#print axioms row5853
#print axioms row5854
#print axioms row5855
#print axioms row5874
#print axioms row5879
#print axioms row5881
#print axioms row5882
#print axioms row5887
#print axioms row5899
#print axioms row5910
#print axioms row5911
#print axioms matched
end Section6Pilot.Attach245752
