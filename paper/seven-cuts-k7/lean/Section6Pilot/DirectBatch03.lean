import Section6Pilot.TradeIndexPairs
namespace Section6Pilot.Direct39666
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 2, 1, 2, 1], [0, 0, 1, 2, 1, 2, 2], [0, 0, 1, 2, 1, 2, 3], [0, 0, 1, 2, 1, 3, 1], [0, 0, 1, 2, 1, 3, 2], [0, 0, 1, 2, 1, 3, 3], [0, 0, 1, 2, 1, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 0, 2, 0, 2], [0, 1, 2, 0, 2, 0, 3], [0, 1, 2, 0, 2, 3, 1], [0, 1, 2, 0, 2, 3, 2], [0, 1, 2, 0, 2, 3, 3], [0, 1, 2, 0, 2, 3, 4], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 2, 0, 1], [0, 1, 2, 3, 2, 0, 2], [0, 1, 2, 3, 2, 0, 3], [0, 1, 2, 3, 2, 0, 4], [0, 1, 2, 3, 2, 3, 1], [0, 1, 2, 3, 2, 3, 2], [0, 1, 2, 3, 2, 3, 3], [0, 1, 2, 3, 2, 3, 4], [0, 1, 2, 3, 2, 4, 1], [0, 1, 2, 3, 2, 4, 2], [0, 1, 2, 3, 2, 4, 3], [0, 1, 2, 3, 2, 4, 4], [0, 1, 2, 3, 2, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25962 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 73 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25962
theorem row25964 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 101 → ¬ val e A B aux 173 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face ⟨0,1,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25964
theorem row25974 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 57 → ¬ val e A B aux 23 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25974
theorem row26005 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 122 → ¬ val e A B aux 157 → ¬ val e A B aux 123 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face (rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26005
theorem row26036 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 27 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26036
theorem row26038 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 124 → ¬ val e A B aux 127 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row26038
theorem row26048 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 50 → ¬ val e A B aux 55 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 54 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26048
theorem row26079 (h : Context G e A B 39666) (aux : Nat → Prop) :
    val e A B aux 148 → ¬ val e A B aux 150 → ¬ val e A B aux 155 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 54 (face (rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row26079
end Section6Pilot.Direct39666
namespace Section6Pilot.Direct39856
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row25233 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25233
theorem row25264 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 127 → ¬ val e A B aux 122 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25264
theorem row25295 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25295
theorem row25326 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 123 → ¬ val e A B aux 125 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25326
theorem row25357 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 39 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 38 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25357
theorem row25359 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 158 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 38 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25359
theorem row25361 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 40 → ¬ val e A B aux 65 → ¬ val e A B aux 43 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 64 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25361
theorem row25392 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 159 → ¬ val e A B aux 184 → ¬ val e A B aux 162 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 64 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25392
theorem row25423 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 67 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 66 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25423
theorem row25425 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 160 → ¬ val e A B aux 186 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 66 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25425
theorem row25427 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 49 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 48 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25427
theorem row25429 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 167 → ¬ val e A B aux 168 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 48 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25429
theorem row25431 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 50 → ¬ val e A B aux 61 → ¬ val e A B aux 53 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 49 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 60 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25431
theorem row25462 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 169 → ¬ val e A B aux 180 → ¬ val e A B aux 172 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 49 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 60 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row25462
theorem row25493 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 51 → ¬ val e A B aux 62 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 50 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25493
theorem row25495 (h : Context G e A B 39856) (aux : Nat → Prop) :
    val e A B aux 170 → ¬ val e A B aux 181 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 50 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row25495
end Section6Pilot.Direct39856
namespace Section6Pilot.Direct39857
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21922 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 15 → ¬ val e A B aux 16 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 14 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21922
theorem row21924 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 111 → ¬ val e A B aux 112 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 14 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21924
theorem row21926 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 17 → ¬ val e A B aux 42 → ¬ val e A B aux 20 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 41 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 19 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21926
theorem row21957 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 113 → ¬ val e A B aux 138 → ¬ val e A B aux 116 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 41 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 19 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row21957
theorem row21996 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 25 → ¬ val e A B aux 26 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21996
theorem row21998 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 121 → ¬ val e A B aux 122 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21998
theorem row22000 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 27 → ¬ val e A B aux 38 → ¬ val e A B aux 30 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22000
theorem row22031 (h : Context G e A B 39857) (aux : Nat → Prop) :
    val e A B aux 123 → ¬ val e A B aux 134 → ¬ val e A B aux 126 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22031
end Section6Pilot.Direct39857
namespace Section6Pilot.Direct39859
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 2, 0, 2], [0, 1, 1, 0, 2, 0, 3], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 0, 1], [0, 1, 2, 0, 3, 0, 2], [0, 1, 2, 0, 3, 0, 3], [0, 1, 2, 0, 3, 0, 4], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18901 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18901
theorem row18903 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 85 → ¬ val e A B aux 86 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨4,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨4,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18903
theorem row18905 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 29 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18905
theorem row18936 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 87 → ¬ val e A B aux 112 → ¬ val e A B aux 90 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18936
theorem row18975 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 13 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18975
theorem row18976 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 53 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18976
theorem row18977 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 95 → ¬ val e A B aux 96 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face ⟨3,6,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,6,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨3,6,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18977
theorem row18979 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 25 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 24 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18979
theorem row19010 (h : Context G e A B 39859) (aux : Nat → Prop) :
    val e A B aux 97 → ¬ val e A B aux 108 → ¬ val e A B aux 100 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 24 (face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row19010
end Section6Pilot.Direct39859
namespace Section6Pilot.Direct39864
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 0, 0, 1], [0, 1, 1, 2, 0, 0, 2], [0, 1, 1, 2, 0, 0, 3], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 0, 1], [0, 1, 1, 2, 3, 0, 2], [0, 1, 1, 2, 3, 0, 3], [0, 1, 1, 2, 3, 0, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row21416 (h : Context G e A B 39864) (aux : Nat → Prop) :
    val e A B aux 40 → ¬ val e A B aux 43 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 42 (face ⟨3,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨3,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21416
theorem row21418 (h : Context G e A B 39864) (aux : Nat → Prop) :
    val e A B aux 136 → ¬ val e A B aux 139 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 42 (face ⟨3,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨3,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21418
theorem row21420 (h : Context G e A B 39864) (aux : Nat → Prop) :
    val e A B aux 41 → ¬ val e A B aux 52 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 40 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21420
theorem row21422 (h : Context G e A B 39864) (aux : Nat → Prop) :
    val e A B aux 137 → ¬ val e A B aux 148 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 40 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row21422
end Section6Pilot.Direct39864
namespace Section6Pilot.Direct40880
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 1], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row22524 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22524
theorem row22555 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 98 → ¬ val e A B aux 104 → ¬ val e A B aux 99 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22555
theorem row22586 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22586
theorem row22617 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 100 → ¬ val e A B aux 102 → ¬ val e A B aux 103 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22617
theorem row22648 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 37 → ¬ val e A B aux 55 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 54 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22648
theorem row22649 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 37 → ¬ val e A B aux 40 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 39 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 36 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22649
theorem row22652 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 133 → ¬ val e A B aux 151 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 54 (face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22652
theorem row22653 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 133 → ¬ val e A B aux 136 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 39 (face ⟨4,5,0,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨4,5,0,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 36 (face ⟨4,5,0,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22653
theorem row22656 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 57 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 56 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22656
theorem row22658 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 134 → ¬ val e A B aux 153 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 56 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22658
theorem row22661 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 44 → ¬ val e A B aux 47 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 46 (face ⟨3,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 43 (face ⟨3,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22661
theorem row22665 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 140 → ¬ val e A B aux 143 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 46 (face ⟨3,5,0,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨3,5,0,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 43 (face ⟨3,5,0,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22665
theorem row22668 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 45 → ¬ val e A B aux 52 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 51 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22668
theorem row22670 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 141 → ¬ val e A B aux 148 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row22670
theorem row22671 (h : Context G e A B 40880) (aux : Nat → Prop) :
    val e A B aux 141 → ¬ val e A B aux 148 → ¬ val e A B aux 171 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 51 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 74 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row22671
end Section6Pilot.Direct40880
namespace Section6Pilot.Direct40888
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 2, 0, 2, 1], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 1], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 1], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 1], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 1], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 3, 0, 3, 1], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 3, 1], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row18774 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18774
theorem row18805 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 82 → ¬ val e A B aux 88 → ¬ val e A B aux 83 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18805
theorem row18836 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18836
theorem row18867 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 84 → ¬ val e A B aux 86 → ¬ val e A B aux 87 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row18867
theorem row18906 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 38 → ¬ val e A B aux 45 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 44 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18906
theorem row18908 (h : Context G e A B 40888) (aux : Nat → Prop) :
    val e A B aux 118 → ¬ val e A B aux 125 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 44 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row18908
end Section6Pilot.Direct40888
namespace Section6Pilot.Direct48020
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 0, 2, 2, 1], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 1], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row15593 (h : Context G e A B 48020) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 54 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 53 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row15593
theorem row15597 (h : Context G e A B 48020) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 55 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 54 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row15597
end Section6Pilot.Direct48020
namespace Section6Pilot.Direct48021
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 1, 0, 0, 2, 2, 1], [0, 1, 0, 0, 2, 2, 2], [0, 1, 0, 0, 2, 2, 3], [0, 1, 0, 0, 2, 3, 1], [0, 1, 0, 0, 2, 3, 2], [0, 1, 0, 0, 2, 3, 3], [0, 1, 0, 0, 2, 3, 4], [0, 1, 0, 2, 3, 3, 1], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 1], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13139 (h : Context G e A B 48021) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 3 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face ⟨1,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨1,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13139
theorem row13141 (h : Context G e A B 48021) (aux : Nat → Prop) :
    val e A B aux 70 → ¬ val e A B aux 72 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face ⟨1,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨1,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨1,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13141
end Section6Pilot.Direct48021
namespace Section6Pilot.Direct48022
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 0, 3, 3, 1], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row13665 (h : Context G e A B 48022) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 38 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 37 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13665
theorem row13667 (h : Context G e A B 48022) (aux : Nat → Prop) :
    val e A B aux 70 → ¬ val e A B aux 107 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 37 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row13667
end Section6Pilot.Direct48022
namespace Section6Pilot.Direct48030
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 1, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3], [0, 0, 1, 1, 2, 3, 1], [0, 0, 1, 1, 2, 3, 2], [0, 0, 1, 1, 2, 3, 3], [0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 2, 2, 0, 0, 1], [0, 1, 2, 2, 0, 0, 2], [0, 1, 2, 2, 0, 0, 3], [0, 1, 2, 2, 0, 3, 1], [0, 1, 2, 2, 0, 3, 2], [0, 1, 2, 2, 0, 3, 3], [0, 1, 2, 2, 0, 3, 4], [0, 1, 2, 2, 3, 0, 1], [0, 1, 2, 2, 3, 0, 2], [0, 1, 2, 2, 3, 0, 3], [0, 1, 2, 2, 3, 0, 4], [0, 1, 2, 2, 3, 3, 1], [0, 1, 2, 2, 3, 3, 2], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 1], [0, 1, 2, 2, 3, 4, 2], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 0, 0, 1], [0, 1, 2, 3, 0, 0, 2], [0, 1, 2, 3, 0, 0, 3], [0, 1, 2, 3, 0, 0, 4], [0, 1, 2, 3, 0, 4, 1], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 4, 0, 1], [0, 1, 2, 3, 4, 0, 2], [0, 1, 2, 3, 4, 0, 3], [0, 1, 2, 3, 4, 0, 4], [0, 1, 2, 3, 4, 0, 5], [0, 1, 2, 3, 4, 4, 1], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 1], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row11988 (h : Context G e A B 48030) (aux : Nat → Prop) :
    val e A B aux 1 → ¬ val e A B aux 29 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 28 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11988
theorem row11990 (h : Context G e A B 48030) (aux : Nat → Prop) :
    val e A B aux 61 → ¬ val e A B aux 89 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 28 (face ⟨0,1,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 0 (face ⟨0,1,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11990
theorem row11992 (h : Context G e A B 48030) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 30 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 29 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11992
theorem row11996 (h : Context G e A B 48030) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 90 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 29 (face ⟨0,1,2,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr (forced (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11996
theorem row11999 (h : Context G e A B 48030) (aux : Nat → Prop) :
    val e A B aux 62 → ¬ val e A B aux 114 → False := by
  intro start deny
  exact deny ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 53 (face ⟨0,1,2,3⟩ 1 3 2 4) (by decide) (by decide +kernel)).mpr (rainbow (r := ⟨0,1,2,3⟩) h.flip (by decide) (by decide) (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨0,1,2,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start)))
#print axioms row11999
end Section6Pilot.Direct48030
namespace Section6Pilot.Direct102176
open C21 C21.Graph Finset Family IndexBasic Section6Pilot.Membership TradeIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}
def wordsForMask : List Word := [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 2, 1, 2], [0, 0, 0, 1, 2, 1, 3], [0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 1, 2, 2, 2], [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 1, 2, 3, 1], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 1, 2, 3, 3], [0, 0, 0, 1, 2, 3, 4], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 2, 1, 2], [0, 0, 1, 0, 2, 1, 3], [0, 0, 1, 0, 2, 2, 1], [0, 0, 1, 0, 2, 2, 2], [0, 0, 1, 0, 2, 2, 3], [0, 0, 1, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 2], [0, 0, 1, 0, 2, 3, 3], [0, 0, 1, 0, 2, 3, 4], [0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 0, 1, 2], [0, 0, 1, 2, 0, 1, 3], [0, 0, 1, 2, 0, 2, 1], [0, 0, 1, 2, 0, 2, 2], [0, 0, 1, 2, 0, 2, 3], [0, 0, 1, 2, 0, 3, 1], [0, 0, 1, 2, 0, 3, 2], [0, 0, 1, 2, 0, 3, 3], [0, 0, 1, 2, 0, 3, 4], [0, 0, 1, 2, 3, 1, 1], [0, 0, 1, 2, 3, 1, 2], [0, 0, 1, 2, 3, 1, 3], [0, 0, 1, 2, 3, 1, 4], [0, 0, 1, 2, 3, 2, 1], [0, 0, 1, 2, 3, 2, 2], [0, 0, 1, 2, 3, 2, 3], [0, 0, 1, 2, 3, 2, 4], [0, 0, 1, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2], [0, 0, 1, 2, 3, 3, 3], [0, 0, 1, 2, 3, 3, 4], [0, 0, 1, 2, 3, 4, 1], [0, 0, 1, 2, 3, 4, 2], [0, 0, 1, 2, 3, 4, 3], [0, 0, 1, 2, 3, 4, 4], [0, 0, 1, 2, 3, 4, 5], [0, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 3, 3], [0, 1, 0, 1, 2, 3, 4], [0, 1, 0, 2, 1, 2, 2], [0, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 1, 3, 3], [0, 1, 0, 2, 1, 3, 4], [0, 1, 0, 2, 3, 2, 2], [0, 1, 0, 2, 3, 2, 3], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 3, 2], [0, 1, 0, 2, 3, 3, 3], [0, 1, 0, 2, 3, 3, 4], [0, 1, 0, 2, 3, 4, 2], [0, 1, 0, 2, 3, 4, 3], [0, 1, 0, 2, 3, 4, 4], [0, 1, 0, 2, 3, 4, 5], [0, 1, 1, 0, 2, 2, 2], [0, 1, 1, 0, 2, 2, 3], [0, 1, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 3, 4], [0, 1, 1, 2, 0, 2, 2], [0, 1, 1, 2, 0, 2, 3], [0, 1, 1, 2, 0, 3, 2], [0, 1, 1, 2, 0, 3, 3], [0, 1, 1, 2, 0, 3, 4], [0, 1, 1, 2, 3, 2, 2], [0, 1, 1, 2, 3, 2, 3], [0, 1, 1, 2, 3, 2, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 0, 1, 2, 2], [0, 1, 2, 0, 1, 2, 3], [0, 1, 2, 0, 1, 3, 2], [0, 1, 2, 0, 1, 3, 3], [0, 1, 2, 0, 1, 3, 4], [0, 1, 2, 0, 3, 2, 2], [0, 1, 2, 0, 3, 2, 3], [0, 1, 2, 0, 3, 2, 4], [0, 1, 2, 0, 3, 3, 2], [0, 1, 2, 0, 3, 3, 3], [0, 1, 2, 0, 3, 3, 4], [0, 1, 2, 0, 3, 4, 2], [0, 1, 2, 0, 3, 4, 3], [0, 1, 2, 0, 3, 4, 4], [0, 1, 2, 0, 3, 4, 5], [0, 1, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 3], [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 0, 3, 3], [0, 1, 2, 1, 0, 3, 4], [0, 1, 2, 1, 3, 2, 2], [0, 1, 2, 1, 3, 2, 3], [0, 1, 2, 1, 3, 2, 4], [0, 1, 2, 1, 3, 3, 2], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 2], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 3, 0, 2, 2], [0, 1, 2, 3, 0, 2, 3], [0, 1, 2, 3, 0, 2, 4], [0, 1, 2, 3, 0, 3, 2], [0, 1, 2, 3, 0, 3, 3], [0, 1, 2, 3, 0, 3, 4], [0, 1, 2, 3, 0, 4, 2], [0, 1, 2, 3, 0, 4, 3], [0, 1, 2, 3, 0, 4, 4], [0, 1, 2, 3, 0, 4, 5], [0, 1, 2, 3, 1, 2, 2], [0, 1, 2, 3, 1, 2, 3], [0, 1, 2, 3, 1, 2, 4], [0, 1, 2, 3, 1, 3, 2], [0, 1, 2, 3, 1, 3, 3], [0, 1, 2, 3, 1, 3, 4], [0, 1, 2, 3, 1, 4, 2], [0, 1, 2, 3, 1, 4, 3], [0, 1, 2, 3, 1, 4, 4], [0, 1, 2, 3, 1, 4, 5], [0, 1, 2, 3, 4, 2, 2], [0, 1, 2, 3, 4, 2, 3], [0, 1, 2, 3, 4, 2, 4], [0, 1, 2, 3, 4, 2, 5], [0, 1, 2, 3, 4, 3, 2], [0, 1, 2, 3, 4, 3, 3], [0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4, 3, 5], [0, 1, 2, 3, 4, 4, 2], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
abbrev val (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (aux : Nat → Prop) :=
  assign (decode wordsForMask) (family G e A) (family G e B) aux

theorem row37943 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 2 → ¬ val e A B aux 8 → ¬ val e A B aux 3 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37943
theorem row37974 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 155 → ¬ val e A B aux 161 → ¬ val e A B aux 156 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 1 (face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 7 (face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 2 (face (rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row37974
theorem row38005 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 4 → ¬ val e A B aux 6 → ¬ val e A B aux 7 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38005
theorem row38036 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 157 → ¬ val e A B aux 159 → ¬ val e A B aux 160 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 3 (face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 5 (face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 6 (face (rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38036
theorem row38067 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 12 → ¬ val e A B aux 18 → ¬ val e A B aux 13 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 11 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 17 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 12 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38067
theorem row38098 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 165 → ¬ val e A B aux 171 → ¬ val e A B aux 166 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,4,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 11 (face ⟨2,5,4,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 17 (face ⟨2,5,4,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 12 (face (rev ⟨2,5,4,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38098
theorem row38129 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 14 → ¬ val e A B aux 16 → ¬ val e A B aux 17 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38129
theorem row38160 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 167 → ¬ val e A B aux 169 → ¬ val e A B aux 170 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 13 (face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 15 (face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 16 (face (rev ⟨2,6,4,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38160
theorem row38191 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 22 → ¬ val e A B aux 28 → ¬ val e A B aux 23 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 21 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 27 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 22 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38191
theorem row38222 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 175 → ¬ val e A B aux 181 → ¬ val e A B aux 176 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,5,3,6⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 21 (face ⟨2,5,3,6⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 27 (face ⟨2,5,3,6⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 22 (face (rev ⟨2,5,3,6⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38222
theorem row38253 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 24 → ¬ val e A B aux 26 → ¬ val e A B aux 27 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 23 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 25 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 26 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38253
theorem row38284 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 177 → ¬ val e A B aux 179 → ¬ val e A B aux 180 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨2,6,3,5⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 23 (face ⟨2,6,3,5⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 25 (face ⟨2,6,3,5⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 26 (face (rev ⟨2,6,3,5⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38284
theorem row38315 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 48 → ¬ val e A B aux 112 → ¬ val e A B aux 62 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 47 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 111 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 61 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38315
theorem row38346 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 201 → ¬ val e A B aux 265 → ¬ val e A B aux 215 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 47 (face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 111 (face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 61 (face (rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38346
theorem row38377 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 53 → ¬ val e A B aux 132 → ¬ val e A B aux 58 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 52 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 131 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 57 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38377
theorem row38408 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 206 → ¬ val e A B aux 285 → ¬ val e A B aux 211 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 52 (face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 131 (face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 57 (face (rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38408
theorem row38439 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 68 → ¬ val e A B aux 82 → ¬ val e A B aux 97 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 67 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 81 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 96 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38439
theorem row38470 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 221 → ¬ val e A B aux 235 → ¬ val e A B aux 250 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 67 (face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 81 (face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 96 (face (rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38470
theorem row38501 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 73 → ¬ val e A B aux 78 → ¬ val e A B aux 122 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 72 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 77 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 121 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38501
theorem row38532 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 226 → ¬ val e A B aux 231 → ¬ val e A B aux 275 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 72 (face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 77 (face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 121 (face (rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38532
theorem row38563 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 88 → ¬ val e A B aux 128 → ¬ val e A B aux 93 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 87 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 127 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 92 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38563
theorem row38594 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 241 → ¬ val e A B aux 281 → ¬ val e A B aux 246 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 87 (face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 127 (face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 92 (face (rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38594
theorem row38625 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 103 → ¬ val e A B aux 108 → ¬ val e A B aux 118 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 102 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 107 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) false 117 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38625
theorem row38656 (h : Context G e A B 102176) (aux : Nat → Prop) :
    val e A B aux 256 → ¬ val e A B aux 261 → ¬ val e A B aux 271 → False := by
  intro start l rr
  rcases eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide) ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 102 (face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) (by decide +kernel)).mp start) with a|a
  · exact l ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 107 (face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
  · exact rr ((literal (ps := decode wordsForMask) (a := family G e A) (b := family G e B) (aux := aux) true 117 (face (rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) (by decide +kernel)).mpr a)
#print axioms row38656
end Section6Pilot.Direct102176
