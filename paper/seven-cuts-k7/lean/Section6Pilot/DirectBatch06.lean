import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct104176
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row26461 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26461
theorem row26492 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 107 → ¬ val e A B aux 102 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26492
theorem row26523 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26523
theorem row26554 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 105 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26554
theorem row26593 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26593
theorem row26595 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 111 → ¬ val e A B aux 118 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26595
theorem row26597 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 44 → ¬ val e A B aux 53 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26597
theorem row26599 (h : Context G e A B 104176) (aux : Nat → Prop) :
    val e A B aux 143 → ¬ val e A B aux 152 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26599
end Section6Pilot.Direct104176
namespace Section6Pilot.Direct104184
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18421 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18421
theorem row18452 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 81 → ¬ val e A B aux 87 → ¬ val e A B aux 82 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18452
theorem row18483 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18483
theorem row18514 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 83 → ¬ val e A B aux 85 → ¬ val e A B aux 86 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18514
theorem row18546 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 14 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18546
theorem row18550 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 90 → ¬ val e A B aux 93 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18550
theorem row18553 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18553
theorem row18555 (h : Context G e A B 104184) (aux : Nat → Prop) :
    val e A B aux 91 → ¬ val e A B aux 98 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18555
end Section6Pilot.Direct104184
namespace Section6Pilot.Direct104368
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22988 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22988
theorem row23019 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 94 → ¬ val e A B aux 100 → ¬ val e A B aux 95 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row23019
theorem row23050 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row23050
theorem row23081 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 96 → ¬ val e A B aux 98 → ¬ val e A B aux 99 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row23081
theorem row23112 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 37 → ¬ val e A B aux 51 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row23112
theorem row23114 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 129 → ¬ val e A B aux 143 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row23114
theorem row23116 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 47 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row23116
theorem row23118 (h : Context G e A B 104368) (aux : Nat → Prop) :
    val e A B aux 134 → ¬ val e A B aux 139 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row23118
end Section6Pilot.Direct104368
namespace Section6Pilot.Direct104376
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18947 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18947
theorem row18978 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 85 → ¬ val e A B aux 80 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18978
theorem row19009 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19009
theorem row19040 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 81 → ¬ val e A B aux 83 → ¬ val e A B aux 84 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19040
theorem row19071 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 37 → ¬ val e A B aux 42 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19071
theorem row19073 (h : Context G e A B 104376) (aux : Nat → Prop) :
    val e A B aux 114 → ¬ val e A B aux 119 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19073
end Section6Pilot.Direct104376
namespace Section6Pilot.Direct104440
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13612 (h : Context G e A B 104440) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13612
theorem row13643 (h : Context G e A B 104440) (aux : Nat → Prop) :
    val e A B aux 64 → ¬ val e A B aux 70 → ¬ val e A B aux 65 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13643
theorem row13674 (h : Context G e A B 104440) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13674
theorem row13705 (h : Context G e A B 104440) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 68 → ¬ val e A B aux 69 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13705
end Section6Pilot.Direct104440
namespace Section6Pilot.Direct106208
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row30223 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30223
theorem row30254 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 111 → ¬ val e A B aux 117 → ¬ val e A B aux 112 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30254
theorem row30285 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30285
theorem row30316 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 113 → ¬ val e A B aux 115 → ¬ val e A B aux 116 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30316
theorem row30347 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30347
theorem row30378 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 128 → ¬ val e A B aux 122 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30378
theorem row30409 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30409
theorem row30440 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 123 → ¬ val e A B aux 125 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30440
theorem row30471 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 24 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30471
theorem row30473 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 130 → ¬ val e A B aux 133 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30473
theorem row30475 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 29 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30475
theorem row30477 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 131 → ¬ val e A B aux 138 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30477
theorem row30479 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 85 → ¬ val e A B aux 50 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 84 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30479
theorem row30510 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 150 → ¬ val e A B aux 194 → ¬ val e A B aux 159 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 84 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30510
theorem row30541 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 56 → ¬ val e A B aux 65 → ¬ val e A B aux 75 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 74 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30541
theorem row30572 (h : Context G e A B 106208) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 174 → ¬ val e A B aux 184 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 74 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30572
end Section6Pilot.Direct106208
namespace Section6Pilot.Direct106210
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21926 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21926
theorem row21957 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 86 → ¬ val e A B aux 93 → ¬ val e A B aux 87 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21957
theorem row21988 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21988
theorem row22019 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 90 → ¬ val e A B aux 91 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22019
theorem row22050 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 14 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22050
theorem row22052 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 95 → ¬ val e A B aux 98 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22052
theorem row22062 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 50 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22062
theorem row22064 (h : Context G e A B 106210) (aux : Nat → Prop) :
    val e A B aux 115 → ¬ val e A B aux 134 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22064
end Section6Pilot.Direct106210
namespace Section6Pilot.Direct106214
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row15959 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row15959
theorem row15990 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 71 → ¬ val e A B aux 78 → ¬ val e A B aux 72 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row15990
theorem row16021 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16021
theorem row16052 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 73 → ¬ val e A B aux 75 → ¬ val e A B aux 76 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16052
theorem row16083 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 14 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16083
theorem row16085 (h : Context G e A B 106214) (aux : Nat → Prop) :
    val e A B aux 80 → ¬ val e A B aux 83 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨3,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨3,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16085
end Section6Pilot.Direct106214
namespace Section6Pilot.Direct106274
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21799 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21799
theorem row21801 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 94 → ¬ val e A B aux 96 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21801
theorem row21803 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 10 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 9 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21803
theorem row21805 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 103 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 9 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21805
theorem row21807 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 28 → ¬ val e A B aux 52 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 27 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21807
theorem row21809 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 145 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 27 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21809
theorem row21811 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 33 → ¬ val e A B aux 69 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 68 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21811
theorem row21813 (h : Context G e A B 106274) (aux : Nat → Prop) :
    val e A B aux 126 → ¬ val e A B aux 162 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 68 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21813
end Section6Pilot.Direct106274
namespace Section6Pilot.Direct106278
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row15119 (h : Context G e A B 106278) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row15119
theorem row15121 (h : Context G e A B 106278) (aux : Nat → Prop) :
    val e A B aux 74 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row15121
theorem row15123 (h : Context G e A B 106278) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 10 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 9 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row15123
end Section6Pilot.Direct106278
namespace Section6Pilot.Direct106280
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row26503 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26503
theorem row26534 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 109 → ¬ val e A B aux 104 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26534
theorem row26565 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26565
theorem row26596 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 107 → ¬ val e A B aux 108 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26596
theorem row26627 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 13 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26627
theorem row26629 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 112 → ¬ val e A B aux 114 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26629
theorem row26631 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 45 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26631
theorem row26633 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 146 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26633
theorem row26635 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 84 → ¬ val e A B aux 41 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 83 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26635
theorem row26666 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 137 → ¬ val e A B aux 185 → ¬ val e A B aux 142 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 83 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26666
theorem row26697 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 56 → ¬ val e A B aux 77 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26697
theorem row26728 (h : Context G e A B 106280) (aux : Nat → Prop) :
    val e A B aux 152 → ¬ val e A B aux 157 → ¬ val e A B aux 178 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26728
end Section6Pilot.Direct106280
namespace Section6Pilot.Direct106284
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row19002 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19002
theorem row19004 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 77 → ¬ val e A B aux 79 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19004
theorem row19006 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 45 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19006
theorem row19007 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 35 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19007
theorem row19009 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 71 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 70 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19009
theorem row19010 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 121 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19010
theorem row19011 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 111 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19011
theorem row19013 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 147 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 70 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19013
theorem row19014 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 26 → ¬ val e A B aux 59 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19014
theorem row19015 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 26 → ¬ val e A B aux 59 → ¬ val e A B aux 31 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19015
theorem row19016 (h : Context G e A B 106284) (aux : Nat → Prop) :
    val e A B aux 102 → ¬ val e A B aux 135 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19016
end Section6Pilot.Direct106284
