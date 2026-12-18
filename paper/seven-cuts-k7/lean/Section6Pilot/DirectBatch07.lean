import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct106296
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22008 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22008
theorem row22039 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 94 → ¬ val e A B aux 89 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22039
theorem row22070 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22070
theorem row22101 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 90 → ¬ val e A B aux 92 → ¬ val e A B aux 93 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22101
theorem row22132 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 13 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22132
theorem row22134 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 99 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22134
theorem row22136 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 31 → ¬ val e A B aux 69 → ¬ val e A B aux 36 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 30 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 68 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22136
theorem row22167 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 117 → ¬ val e A B aux 155 → ¬ val e A B aux 122 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 30 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 68 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22167
theorem row22198 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 46 → ¬ val e A B aux 51 → ¬ val e A B aux 62 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22198
theorem row22229 (h : Context G e A B 106296) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 137 → ¬ val e A B aux 148 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22229
end Section6Pilot.Direct106296
namespace Section6Pilot.Direct106344
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row19227 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19227
theorem row19258 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 81 → ¬ val e A B aux 87 → ¬ val e A B aux 82 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19258
theorem row19289 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19289
theorem row19320 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 83 → ¬ val e A B aux 85 → ¬ val e A B aux 86 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19320
theorem row19351 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 38 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19351
theorem row19353 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 117 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19353
theorem row19355 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 29 → ¬ val e A B aux 34 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 33 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19355
theorem row19357 (h : Context G e A B 106344) (aux : Nat → Prop) :
    val e A B aux 108 → ¬ val e A B aux 113 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 33 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19357
end Section6Pilot.Direct106344
namespace Section6Pilot.Direct106352
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22530 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22530
theorem row22561 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 84 → ¬ val e A B aux 90 → ¬ val e A B aux 85 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22561
theorem row22592 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22592
theorem row22623 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 86 → ¬ val e A B aux 88 → ¬ val e A B aux 89 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22623
theorem row22654 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 29 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22654
theorem row22656 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 106 → ¬ val e A B aux 111 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22656
theorem row22658 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 48 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22658
theorem row22660 (h : Context G e A B 106352) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 130 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22660
end Section6Pilot.Direct106352
namespace Section6Pilot.Direct106360
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row16049 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16049
theorem row16080 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 69 → ¬ val e A B aux 75 → ¬ val e A B aux 70 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16080
theorem row16111 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16111
theorem row16142 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 71 → ¬ val e A B aux 73 → ¬ val e A B aux 74 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row16142
theorem row16173 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 29 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16173
theorem row16175 (h : Context G e A B 106360) (aux : Nat → Prop) :
    val e A B aux 91 → ¬ val e A B aux 96 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row16175
end Section6Pilot.Direct106360
namespace Section6Pilot.Direct106488
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row11905 (h : Context G e A B 106488) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row11905
theorem row11936 (h : Context G e A B 106488) (aux : Nat → Prop) :
    val e A B aux 57 → ¬ val e A B aux 63 → ¬ val e A B aux 58 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row11936
theorem row11967 (h : Context G e A B 106488) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row11967
end Section6Pilot.Direct106488
namespace Section6Pilot.Direct111558
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 1, 2, 0, 2], [0, 0, 1, 1, 2, 0, 3], [0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 0, 1], [0, 0, 1, 2, 3, 0, 2], [0, 0, 1, 2, 3, 0, 3], [0, 0, 1, 2, 3, 0, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18057 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18057
theorem row18059 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 80 → ¬ val e A B aux 82 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18059
theorem row18063 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 89 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 9 (face ⟨4,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨4,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18063
theorem row18065 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 11 → ¬ val e A B aux 14 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨4,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 10 (face ⟨4,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18065
theorem row18067 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 90 → ¬ val e A B aux 93 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨4,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 10 (face ⟨4,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18067
theorem row18069 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 24 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18069
theorem row18071 (h : Context G e A B 111558) (aux : Nat → Prop) :
    val e A B aux 91 → ¬ val e A B aux 103 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18071
end Section6Pilot.Direct111558
namespace Section6Pilot.Direct111564
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 1, 2, 0, 2], [0, 0, 1, 1, 2, 0, 3], [0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 0, 1], [0, 0, 1, 2, 3, 0, 2], [0, 0, 1, 2, 3, 0, 3], [0, 0, 1, 2, 3, 0, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18637 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 80 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨4,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨4,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18637
theorem row18641 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 81 → ¬ val e A B aux 84 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face ⟨4,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨4,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18641
theorem row18646 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 72 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 71 (face ⟨0,1,2,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,1,2,3⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18646
theorem row18650 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 149 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 71 (face ⟨0,1,2,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18650
theorem row18651 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 43 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18651
theorem row18652 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 33 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 32 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18652
theorem row18654 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 72 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 71 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18654
theorem row18655 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 120 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18655
theorem row18656 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 110 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 32 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18656
theorem row18658 (h : Context G e A B 111564) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 149 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 71 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18658
end Section6Pilot.Direct111564
namespace Section6Pilot.Direct111566
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 1, 2, 0, 2], [0, 0, 1, 1, 2, 0, 3], [0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 0, 1], [0, 0, 1, 2, 3, 0, 2], [0, 0, 1, 2, 3, 0, 3], [0, 0, 1, 2, 3, 0, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13304 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨4,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨4,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13304
theorem row13306 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 64 → ¬ val e A B aux 65 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨4,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨4,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13306
theorem row13307 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 64 → ¬ val e A B aux 75 → ¬ val e A B aux 65 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,3,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face ⟨2,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13307
theorem row13308 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 7 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face ⟨4,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨4,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13308
theorem row13309 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 40 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,1,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13309
theorem row13310 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 69 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face ⟨4,5,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨4,5,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13310
theorem row13311 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 102 → ¬ val e A B aux 69 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,1,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row13311
theorem row13312 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 41 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13312
theorem row13313 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 17 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13313
theorem row13315 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 5 → ¬ val e A B aux 57 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,1,2,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,1,2,3⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13315
theorem row13316 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 103 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13316
theorem row13317 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 79 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨2,3,0,1⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,3,0,1⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨2,3,0,1⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13317
theorem row13319 (h : Context G e A B 111566) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 119 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,1,2,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 4 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13319
end Section6Pilot.Direct111566
namespace Section6Pilot.Direct112460
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row19317 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 52 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19317
theorem row19319 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 78 → ¬ val e A B aux 129 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19319
theorem row19321 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 53 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19321
theorem row19325 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 79 → ¬ val e A B aux 130 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19325
theorem row19337 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 60 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19337
theorem row19339 (h : Context G e A B 112460) (aux : Nat → Prop) :
    val e A B aux 99 → ¬ val e A B aux 137 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row19339
end Section6Pilot.Direct112460
namespace Section6Pilot.Direct112461
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13511 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 22 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13511
theorem row13512 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 15 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13512
theorem row13514 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 56 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13514
theorem row13515 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 83 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13515
theorem row13516 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13516
theorem row13518 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 117 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13518
theorem row13519 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 6 → ¬ val e A B aux 44 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13519
theorem row13521 (h : Context G e A B 112461) (aux : Nat → Prop) :
    val e A B aux 67 → ¬ val e A B aux 105 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13521
end Section6Pilot.Direct112461
namespace Section6Pilot.Direct112462
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row11543 (h : Context G e A B 112462) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 32 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 31 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11543
theorem row11545 (h : Context G e A B 112462) (aux : Nat → Prop) :
    val e A B aux 58 → ¬ val e A B aux 89 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 31 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11545
end Section6Pilot.Direct112462
namespace Section6Pilot.Direct112468
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 0, 1, 1, 2], [0, 1, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 2, 3], [0, 1, 0, 0, 2, 1, 2], [0, 1, 0, 0, 2, 1, 3], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 1, 1, 2], [0, 1, 0, 2, 1, 1, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 1, 2], [0, 1, 0, 2, 3, 1, 3], [0, 1, 0, 2, 3, 1, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 0, 1, 1, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 1, 2], [0, 1, 2, 0, 3, 1, 3], [0, 1, 2, 0, 3, 1, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 1, 1, 2], [0, 1, 2, 2, 1, 1, 3], [0, 1, 2, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3, 3], [0, 1, 2, 2, 1, 3, 4], [0, 1, 2, 2, 3, 1, 2], [0, 1, 2, 2, 3, 1, 3], [0, 1, 2, 2, 3, 1, 4], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 1, 1, 2], [0, 1, 2, 3, 1, 1, 3], [0, 1, 2, 3, 1, 1, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 1, 2], [0, 1, 2, 3, 4, 1, 3], [0, 1, 2, 3, 4, 1, 4], [0, 1, 2, 3, 4, 1, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25666 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 65 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25666
theorem row25668 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 91 → ¬ val e A B aux 155 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25668
theorem row25670 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 66 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25670
theorem row25672 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 92 → ¬ val e A B aux 156 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25672
theorem row25674 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 18 → ¬ val e A B aux 25 → ¬ val e A B aux 19 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25674
theorem row25705 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 108 → ¬ val e A B aux 115 → ¬ val e A B aux 109 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face (rev ⟨1,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25705
theorem row25736 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 20 → ¬ val e A B aux 24 → ¬ val e A B aux 21 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 19 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25736
theorem row25767 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 110 → ¬ val e A B aux 114 → ¬ val e A B aux 111 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 19 (face ⟨1,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨1,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face (rev ⟨1,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25767
theorem row25798 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 27 → ¬ val e A B aux 73 → ¬ val e A B aux 28 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 27 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25798
theorem row25829 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 117 → ¬ val e A B aux 163 → ¬ val e A B aux 118 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 27 (face (rev ⟨0,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25829
theorem row25860 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 72 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 71 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25860
theorem row25891 (h : Context G e A B 112468) (aux : Nat → Prop) :
    val e A B aux 132 → ¬ val e A B aux 162 → ¬ val e A B aux 133 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 71 (face ⟨0,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨0,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25891
end Section6Pilot.Direct112468
