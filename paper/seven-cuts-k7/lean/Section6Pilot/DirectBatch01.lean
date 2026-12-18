import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct35628
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 0, 1], [0, 1, 0, 2, 3, 0, 2], [0, 1, 0, 2, 3, 0, 3], [0, 1, 0, 2, 3, 0, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row35580 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35580
theorem row35642 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35642
theorem row35673 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 154 → ¬ val e A B aux 156 → ¬ val e A B aux 157 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35673
theorem row35735 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 179 → ¬ val e A B aux 200 → ¬ val e A B aux 180 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35735
theorem row35898 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 44 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35898
theorem row35900 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 191 → ¬ val e A B aux 194 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35900
theorem row35902 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 119 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 118 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35902
theorem row35904 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 192 → ¬ val e A B aux 269 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 118 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35904
theorem row35906 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 67 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35906
theorem row35908 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 216 → ¬ val e A B aux 217 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35908
theorem row35910 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 68 → ¬ val e A B aux 79 → ¬ val e A B aux 71 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 67 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 78 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 70 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row35910
theorem row35972 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 69 → ¬ val e A B aux 97 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 96 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 68 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35972
theorem row35974 (h : Context G e A B 35628) (aux : Nat → Prop) :
    val e A B aux 219 → ¬ val e A B aux 247 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 96 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 68 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row35974
end Section6Pilot.Direct35628
namespace Section6Pilot.Direct35629
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 1, 2, 0, 2], [0, 1, 0, 1, 2, 0, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 0, 1], [0, 1, 0, 2, 3, 0, 2], [0, 1, 0, 2, 3, 0, 3], [0, 1, 0, 2, 3, 0, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 0, 1], [0, 1, 2, 3, 1, 0, 2], [0, 1, 2, 3, 1, 0, 3], [0, 1, 2, 3, 1, 0, 4], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row30295 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 23 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30295
theorem row30326 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 125 → ¬ val e A B aux 146 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30326
theorem row30357 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 56 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30357
theorem row30388 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 127 → ¬ val e A B aux 179 → ¬ val e A B aux 130 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30388
theorem row30427 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 22 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30427
theorem row30458 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 145 → ¬ val e A B aux 136 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30458
theorem row30489 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 17 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30489
theorem row30491 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 137 → ¬ val e A B aux 140 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨3,5,0,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨3,5,0,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30491
theorem row30501 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 40 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30501
theorem row30502 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 66 → ¬ val e A B aux 40 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30502
theorem row30503 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 162 → ¬ val e A B aux 163 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨2,6,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨2,6,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face ⟨2,6,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row30503
theorem row30505 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 52 → ¬ val e A B aux 44 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30505
theorem row30536 (h : Context G e A B 35629) (aux : Nat → Prop) :
    val e A B aux 164 → ¬ val e A B aux 175 → ¬ val e A B aux 167 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,2,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face (rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row30536
end Section6Pilot.Direct35629
namespace Section6Pilot.Direct36644
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 1], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 2, 1], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row37266 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37266
theorem row37297 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 152 → ¬ val e A B aux 158 → ¬ val e A B aux 153 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37297
theorem row37328 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37328
theorem row37359 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 154 → ¬ val e A B aux 156 → ¬ val e A B aux 157 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37359
theorem row37390 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 18 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37390
theorem row37421 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 162 → ¬ val e A B aux 168 → ¬ val e A B aux 163 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37421
theorem row37452 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37452
theorem row37483 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 164 → ¬ val e A B aux 166 → ¬ val e A B aux 167 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37483
theorem row37522 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 39 → ¬ val e A B aux 98 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 97 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row37522
theorem row37524 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 189 → ¬ val e A B aux 248 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 97 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row37524
theorem row37534 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 46 → ¬ val e A B aux 124 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 123 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 45 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row37534
theorem row37536 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 196 → ¬ val e A B aux 274 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 123 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 45 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row37536
theorem row37546 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 66 → ¬ val e A B aux 119 → ¬ val e A B aux 73 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 118 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37546
theorem row37577 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 216 → ¬ val e A B aux 269 → ¬ val e A B aux 223 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 118 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37577
theorem row37616 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 86 → ¬ val e A B aux 93 → ¬ val e A B aux 106 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 92 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 105 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37616
theorem row37647 (h : Context G e A B 36644) (aux : Nat → Prop) :
    val e A B aux 236 → ¬ val e A B aux 243 → ¬ val e A B aux 256 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 92 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 105 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37647
end Section6Pilot.Direct36644
namespace Section6Pilot.Direct36652
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 1], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 1], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 1], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 1], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 1], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 1], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 1], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row31136 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31136
theorem row31167 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 122 → ¬ val e A B aux 128 → ¬ val e A B aux 123 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31167
theorem row31198 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31198
theorem row31229 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 124 → ¬ val e A B aux 126 → ¬ val e A B aux 127 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row31229
theorem row31284 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 36 → ¬ val e A B aux 94 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 93 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 35 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31284
theorem row31286 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 156 → ¬ val e A B aux 214 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 93 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 35 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31286
theorem row31296 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 56 → ¬ val e A B aux 76 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 75 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31296
theorem row31298 (h : Context G e A B 36652) (aux : Nat → Prop) :
    val e A B aux 176 → ¬ val e A B aux 196 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 75 (face ⟨1,3,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,3,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨1,3,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row31298
end Section6Pilot.Direct36652
namespace Section6Pilot.Direct39572
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 0, 2, 2, 1], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 1], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row29818 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 87 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29818
theorem row29822 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 88 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 87 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29822
theorem row29826 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 113 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 112 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29826
theorem row29828 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 148 → ¬ val e A B aux 253 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 112 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29828
theorem row29830 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 9 → ¬ val e A B aux 114 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 113 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29830
theorem row29832 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 149 → ¬ val e A B aux 254 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 113 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29832
theorem row29834 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 28 → ¬ val e A B aux 30 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face ⟨1,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 27 (face ⟨1,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29834
theorem row29840 (h : Context G e A B 39572) (aux : Nat → Prop) :
    val e A B aux 175 → ¬ val e A B aux 177 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 34 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row29840
end Section6Pilot.Direct39572
namespace Section6Pilot.Direct39574
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25641 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 60 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 59 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25641
theorem row25643 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 114 → ¬ val e A B aux 173 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 59 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25643
theorem row25653 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 86 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 85 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25653
theorem row25655 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 199 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 85 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25655
theorem row25669 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 50 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨1,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨1,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25669
theorem row25671 (h : Context G e A B 39574) (aux : Nat → Prop) :
    val e A B aux 161 → ¬ val e A B aux 163 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨1,6,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨1,6,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25671
end Section6Pilot.Direct39574
namespace Section6Pilot.Direct39582
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22025 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 41 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22025
theorem row22029 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 95 → ¬ val e A B aux 134 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22029
theorem row22033 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 8 → ¬ val e A B aux 66 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 65 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22033
theorem row22037 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 159 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 65 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22037
theorem row22041 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 9 → ¬ val e A B aux 67 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22041
theorem row22045 (h : Context G e A B 39582) (aux : Nat → Prop) :
    val e A B aux 102 → ¬ val e A B aux 160 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 8 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22045
end Section6Pilot.Direct39582
namespace Section6Pilot.Direct39584
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 0, 1, 2, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 3], [0, 1, 0, 1, 2, 2, 1], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 1], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 0, 2, 1], [0, 1, 0, 2, 0, 2, 2], [0, 1, 0, 2, 0, 2, 3], [0, 1, 0, 2, 0, 3, 1], [0, 1, 0, 2, 0, 3, 2], [0, 1, 0, 2, 0, 3, 3], [0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 1, 0, 0, 2], [0, 1, 2, 1, 0, 0, 3], [0, 1, 2, 1, 0, 3, 1], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 1, 2, 0, 3], [0, 1, 2, 1, 2, 3, 1], [0, 1, 2, 1, 2, 3, 2], [0, 1, 2, 1, 2, 3, 3], [0, 1, 2, 1, 2, 3, 4], [0, 1, 2, 1, 3, 0, 1], [0, 1, 2, 1, 3, 0, 2], [0, 1, 2, 1, 3, 0, 3], [0, 1, 2, 1, 3, 0, 4], [0, 1, 2, 1, 3, 3, 1], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 1], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row50456 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50456
theorem row50487 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 202 → ¬ val e A B aux 208 → ¬ val e A B aux 203 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50487
theorem row50518 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50518
theorem row50549 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 204 → ¬ val e A B aux 206 → ¬ val e A B aux 207 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50549
theorem row50580 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 19 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50580
theorem row50611 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 212 → ¬ val e A B aux 219 → ¬ val e A B aux 213 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,4,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,4,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 18 (face ⟨2,4,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,4,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50611
theorem row50642 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50642
theorem row50673 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 214 → ¬ val e A B aux 216 → ¬ val e A B aux 217 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50673
theorem row50704 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 21 → ¬ val e A B aux 173 → ¬ val e A B aux 24 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 20 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 172 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50704
theorem row50735 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 221 → ¬ val e A B aux 373 → ¬ val e A B aux 224 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 20 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 172 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face (rev ⟨0,1,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50735
theorem row50766 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 174 → ¬ val e A B aux 29 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 173 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face (rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50766
theorem row50797 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 222 → ¬ val e A B aux 374 → ¬ val e A B aux 229 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,1,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨0,1,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 173 (face ⟨0,1,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face (rev ⟨0,1,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50797
theorem row50828 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 42 → ¬ val e A B aux 56 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 55 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50828
theorem row50859 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 242 → ¬ val e A B aux 256 → ¬ val e A B aux 243 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 55 (face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50859
theorem row50890 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 44 → ¬ val e A B aux 146 → ¬ val e A B aux 47 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 145 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50890
theorem row50921 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 244 → ¬ val e A B aux 346 → ¬ val e A B aux 247 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 145 (face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face (rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50921
theorem row50952 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 148 → ¬ val e A B aux 64 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 147 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 63 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50952
theorem row50983 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 245 → ¬ val e A B aux 348 → ¬ val e A B aux 264 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 147 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 63 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row50983
theorem row51014 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 53 → ¬ val e A B aux 54 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 53 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51014
theorem row51045 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 251 → ¬ val e A B aux 253 → ¬ val e A B aux 254 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨1,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨1,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 53 (face (rev ⟨1,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51045
theorem row51076 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 72 → ¬ val e A B aux 117 → ¬ val e A B aux 73 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 71 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 116 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51076
theorem row51107 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 272 → ¬ val e A B aux 317 → ¬ val e A B aux 273 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 71 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 116 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51107
theorem row51138 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 74 → ¬ val e A B aux 99 → ¬ val e A B aux 77 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 73 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 98 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 76 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51138
theorem row51169 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 274 → ¬ val e A B aux 299 → ¬ val e A B aux 277 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 73 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 98 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 76 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51169
theorem row51200 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 75 → ¬ val e A B aux 101 → ¬ val e A B aux 121 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 74 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 100 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 120 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51200
theorem row51231 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 275 → ¬ val e A B aux 301 → ¬ val e A B aux 321 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 74 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 100 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 120 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51231
theorem row51262 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 157 → ¬ val e A B aux 83 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 81 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 156 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 82 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51262
theorem row51293 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 282 → ¬ val e A B aux 357 → ¬ val e A B aux 283 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 81 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 156 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 82 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51293
theorem row51324 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 84 → ¬ val e A B aux 95 → ¬ val e A B aux 87 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 83 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 94 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 86 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51324
theorem row51355 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 284 → ¬ val e A B aux 295 → ¬ val e A B aux 287 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 83 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 94 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 86 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51355
theorem row51386 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 85 → ¬ val e A B aux 96 → ¬ val e A B aux 161 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 84 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 95 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 160 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51386
theorem row51417 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 285 → ¬ val e A B aux 296 → ¬ val e A B aux 361 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 84 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 95 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 160 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51417
theorem row51448 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 108 → ¬ val e A B aux 110 → ¬ val e A B aux 115 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 107 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 109 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 114 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51448
theorem row51479 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 308 → ¬ val e A B aux 310 → ¬ val e A B aux 315 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 107 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 109 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 114 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51479
theorem row51510 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 129 → ¬ val e A B aux 156 → ¬ val e A B aux 130 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 128 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 155 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 129 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51510
theorem row51541 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 329 → ¬ val e A B aux 356 → ¬ val e A B aux 330 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 128 (face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 155 (face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 129 (face (rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51541
theorem row51572 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 135 → ¬ val e A B aux 138 → ¬ val e A B aux 142 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 134 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 137 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 141 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51572
theorem row51603 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 335 → ¬ val e A B aux 338 → ¬ val e A B aux 342 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 134 (face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 137 (face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 141 (face (rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51603
theorem row51634 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 136 → ¬ val e A B aux 139 → ¬ val e A B aux 169 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 135 (face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 138 (face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 168 (face (rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51634
theorem row51665 (h : Context G e A B 39584) (aux : Nat → Prop) :
    val e A B aux 336 → ¬ val e A B aux 339 → ¬ val e A B aux 369 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,5,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 135 (face ⟨0,5,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 138 (face ⟨0,5,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 168 (face (rev ⟨0,5,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row51665
end Section6Pilot.Direct39584
