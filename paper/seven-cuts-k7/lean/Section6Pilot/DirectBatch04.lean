import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct102178
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row31541 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31541
theorem row31572 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 125 → ¬ val e A B aux 131 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31572
theorem row31603 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31603
theorem row31634 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 127 → ¬ val e A B aux 129 → ¬ val e A B aux 130 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31634
theorem row31665 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 18 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31665
theorem row31696 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 141 → ¬ val e A B aux 136 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31696
theorem row31727 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31727
theorem row31758 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 137 → ¬ val e A B aux 139 → ¬ val e A B aux 140 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31758
theorem row31789 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 67 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31789
theorem row31791 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 161 → ¬ val e A B aux 190 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31791
theorem row31793 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 43 → ¬ val e A B aux 92 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 91 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31793
theorem row31795 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 166 → ¬ val e A B aux 215 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 91 (face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31795
theorem row31797 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 58 → ¬ val e A B aux 98 → ¬ val e A B aux 63 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 57 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 97 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 62 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31797
theorem row31828 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 181 → ¬ val e A B aux 221 → ¬ val e A B aux 186 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 57 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 97 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 62 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31828
theorem row31859 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 73 → ¬ val e A B aux 78 → ¬ val e A B aux 88 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 87 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31859
theorem row31890 (h : Context G e A B 102178) (aux : Nat → Prop) :
    val e A B aux 196 → ¬ val e A B aux 201 → ¬ val e A B aux 211 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 87 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31890
end Section6Pilot.Direct102178
namespace Section6Pilot.Direct102182
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25769 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25769
theorem row25800 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 111 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25800
theorem row25831 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25831
theorem row25862 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 107 → ¬ val e A B aux 109 → ¬ val e A B aux 110 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25862
theorem row25893 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 18 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25893
theorem row25924 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 115 → ¬ val e A B aux 121 → ¬ val e A B aux 116 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25924
theorem row25955 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25955
theorem row25986 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 117 → ¬ val e A B aux 119 → ¬ val e A B aux 120 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25986
theorem row26017 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 78 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26017
theorem row26048 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 141 → ¬ val e A B aux 181 → ¬ val e A B aux 146 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26048
theorem row26079 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 53 → ¬ val e A B aux 58 → ¬ val e A B aux 68 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 57 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 67 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26079
theorem row26110 (h : Context G e A B 102182) (aux : Nat → Prop) :
    val e A B aux 156 → ¬ val e A B aux 161 → ¬ val e A B aux 171 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 57 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 67 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26110
end Section6Pilot.Direct102182
namespace Section6Pilot.Direct102188
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row26836 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26836
theorem row26867 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 100 → ¬ val e A B aux 106 → ¬ val e A B aux 101 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26867
theorem row26898 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26898
theorem row26929 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 102 → ¬ val e A B aux 104 → ¬ val e A B aux 105 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26929
theorem row26968 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 33 → ¬ val e A B aux 77 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26968
theorem row26970 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 131 → ¬ val e A B aux 175 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26970
theorem row26972 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 63 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 62 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26972
theorem row26974 (h : Context G e A B 102188) (aux : Nat → Prop) :
    val e A B aux 146 → ¬ val e A B aux 161 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 62 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26974
end Section6Pilot.Direct102188
namespace Section6Pilot.Direct104012
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row31620 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 78 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31620
theorem row31622 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 198 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31622
theorem row31632 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 98 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 97 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31632
theorem row31634 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 128 → ¬ val e A B aux 218 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 97 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31634
theorem row31644 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 28 → ¬ val e A B aux 61 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 27 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31644
theorem row31646 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 148 → ¬ val e A B aux 181 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 27 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31646
theorem row31656 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 35 → ¬ val e A B aux 86 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31656
theorem row31658 (h : Context G e A B 104012) (aux : Nat → Prop) :
    val e A B aux 155 → ¬ val e A B aux 206 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31658
end Section6Pilot.Direct104012
namespace Section6Pilot.Direct104013
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21629 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 34 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21629
theorem row21633 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 3 → ¬ val e A B aux 37 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21633
theorem row21634 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 3 → ¬ val e A B aux 22 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21634
theorem row21637 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 96 → ¬ val e A B aux 130 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21637
theorem row21638 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 96 → ¬ val e A B aux 115 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21638
theorem row21641 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 59 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21641
theorem row21643 (h : Context G e A B 104013) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 152 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21643
end Section6Pilot.Direct104013
namespace Section6Pilot.Direct104020
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 0, 1, 1, 2], [0, 1, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 2, 3], [0, 1, 0, 0, 2, 1, 2], [0, 1, 0, 0, 2, 1, 3], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row36928 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 86 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36928
theorem row36930 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 129 → ¬ val e A B aux 214 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36930
theorem row36932 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 87 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36932
theorem row36934 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 130 → ¬ val e A B aux 215 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row36934
theorem row36952 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 29 → ¬ val e A B aux 36 → ¬ val e A B aux 30 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36952
theorem row36983 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 164 → ¬ val e A B aux 158 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row36983
theorem row37014 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 35 → ¬ val e A B aux 32 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 34 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37014
theorem row37045 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 159 → ¬ val e A B aux 163 → ¬ val e A B aux 160 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37045
theorem row37076 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 94 → ¬ val e A B aux 39 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 93 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37076
theorem row37107 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 166 → ¬ val e A B aux 222 → ¬ val e A B aux 167 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 93 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37107
theorem row37146 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 58 → ¬ val e A B aux 93 → ¬ val e A B aux 59 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 57 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 92 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 58 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37146
theorem row37177 (h : Context G e A B 104020) (aux : Nat → Prop) :
    val e A B aux 186 → ¬ val e A B aux 221 → ¬ val e A B aux 187 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 57 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 92 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 58 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37177
end Section6Pilot.Direct104020
namespace Section6Pilot.Direct104021
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 0, 1, 1, 2], [0, 1, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 2, 3], [0, 1, 0, 0, 2, 1, 2], [0, 1, 0, 0, 2, 1, 3], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25293 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 9 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25293
theorem row25324 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 110 → ¬ val e A B aux 104 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25324
theorem row25355 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 8 → ¬ val e A B aux 5 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25355
theorem row25386 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 105 → ¬ val e A B aux 109 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25386
theorem row25417 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 67 → ¬ val e A B aux 12 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25417
theorem row25448 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 112 → ¬ val e A B aux 168 → ¬ val e A B aux 113 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25448
theorem row25487 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 66 → ¬ val e A B aux 32 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25487
theorem row25518 (h : Context G e A B 104021) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 167 → ¬ val e A B aux 133 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25518
end Section6Pilot.Direct104021
namespace Section6Pilot.Direct104022
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row26648 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 57 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26648
theorem row26652 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 100 → ¬ val e A B aux 155 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26652
theorem row26656 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26656
theorem row26660 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 106 → ¬ val e A B aux 174 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26660
theorem row26664 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 9 → ¬ val e A B aux 77 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26664
theorem row26668 (h : Context G e A B 104022) (aux : Nat → Prop) :
    val e A B aux 107 → ¬ val e A B aux 175 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26668
end Section6Pilot.Direct104022
namespace Section6Pilot.Direct104030
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18768 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 36 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18768
theorem row18770 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 114 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18770
theorem row18772 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 37 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18772
theorem row18776 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 80 → ¬ val e A B aux 115 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18776
theorem row18788 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 9 → ¬ val e A B aux 57 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18788
theorem row18789 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 9 → ¬ val e A B aux 16 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18789
theorem row18792 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 87 → ¬ val e A B aux 135 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18792
theorem row18793 (h : Context G e A B 104030) (aux : Nat → Prop) :
    val e A B aux 87 → ¬ val e A B aux 94 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,4,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,4,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨2,4,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18793
end Section6Pilot.Direct104030
namespace Section6Pilot.Direct104096
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 1, 2], [0, 1, 0, 1, 2, 1, 3], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 1, 2], [0, 1, 0, 2, 0, 1, 3], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 0, 2, 1, 3], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 1, 0, 1, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 1, 2], [0, 1, 2, 1, 2, 1, 3], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 1, 2], [0, 1, 2, 1, 3, 1, 3], [0, 1, 2, 1, 3, 1, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 1, 2], [0, 1, 2, 3, 0, 1, 3], [0, 1, 2, 3, 0, 1, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 1, 2], [0, 1, 2, 3, 2, 1, 3], [0, 1, 2, 3, 2, 1, 4], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row43465 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43465
theorem row43496 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 163 → ¬ val e A B aux 169 → ¬ val e A B aux 164 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43496
theorem row43527 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43527
theorem row43558 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 167 → ¬ val e A B aux 168 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43558
theorem row43589 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43589
theorem row43620 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 173 → ¬ val e A B aux 180 → ¬ val e A B aux 174 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43620
theorem row43651 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43651
theorem row43682 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 175 → ¬ val e A B aux 177 → ¬ val e A B aux 178 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43682
theorem row43713 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 139 → ¬ val e A B aux 24 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 138 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43713
theorem row43744 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 182 → ¬ val e A B aux 300 → ¬ val e A B aux 185 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 138 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43744
theorem row43775 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 140 → ¬ val e A B aux 29 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 139 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face (rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43775
theorem row43806 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 183 → ¬ val e A B aux 301 → ¬ val e A B aux 190 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 139 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face (rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43806
theorem row43837 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 56 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43837
theorem row43868 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 203 → ¬ val e A B aux 217 → ¬ val e A B aux 204 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43868
theorem row43899 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 44 → ¬ val e A B aux 117 → ¬ val e A B aux 45 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 116 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43899
theorem row43930 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 205 → ¬ val e A B aux 278 → ¬ val e A B aux 206 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨0,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 116 (face ⟨0,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face (rev ⟨0,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43930
theorem row43961 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 46 → ¬ val e A B aux 120 → ¬ val e A B aux 65 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 119 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43961
theorem row43992 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 207 → ¬ val e A B aux 281 → ¬ val e A B aux 226 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 119 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row43992
theorem row44023 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 55 → ¬ val e A B aux 52 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 54 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44023
theorem row44054 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 212 → ¬ val e A B aux 216 → ¬ val e A B aux 213 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨1,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 54 (face ⟨1,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face (rev ⟨1,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44054
theorem row44085 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 71 → ¬ val e A B aux 85 → ¬ val e A B aux 100 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 70 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 84 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 99 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44085
theorem row44116 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 232 → ¬ val e A B aux 246 → ¬ val e A B aux 261 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 70 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 84 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 99 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44116
theorem row44147 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 76 → ¬ val e A B aux 81 → ¬ val e A B aux 130 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 80 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 129 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44147
theorem row44178 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 237 → ¬ val e A B aux 242 → ¬ val e A B aux 291 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 80 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 129 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44178
theorem row44209 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 91 → ¬ val e A B aux 136 → ¬ val e A B aux 93 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 90 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 135 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 92 (face (rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44209
theorem row44240 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 252 → ¬ val e A B aux 297 → ¬ val e A B aux 254 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 90 (face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 135 (face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 92 (face (rev ⟨0,3,1,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44240
theorem row44271 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 106 → ¬ val e A B aux 116 → ¬ val e A B aux 107 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 105 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 115 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 106 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44271
theorem row44302 (h : Context G e A B 104096) (aux : Nat → Prop) :
    val e A B aux 267 → ¬ val e A B aux 277 → ¬ val e A B aux 268 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 105 (face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 115 (face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 106 (face (rev ⟨0,4,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row44302
end Section6Pilot.Direct104096
